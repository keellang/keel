#include "keel_rt_internal.h"

/* ============================================================================
 * Exact IEEE 754 binary64 dyadic rational formatter
 * Matches lib/support/float_fmt.ml and runtime/keel_wasm_host.mjs byte-for-byte:
 *   NaN, +inf, -inf, -0., 0., and 12 significant decimal digits with
 *   round-half-to-even (C %.12g style with OCaml trailing dot / 2-digit exp).
 * ============================================================================ */

#define BIGINT_BASE 1000000000U /* 10^9 per uint32_t limb */
#define BIGINT_MAX_LIMBS 160    /* > 1440 decimal digits; max needed < 400 */

typedef struct BigUint {
    int len;
    uint32_t limbs[BIGINT_MAX_LIMBS]; /* little-endian base 10^9 */
} BigUint;

static void bu_trim(BigUint *a) {
    while (a->len > 1 && a->limbs[a->len - 1] == 0) {
        a->len--;
    }
}

static void bu_from_u64(BigUint *a, uint64_t n) {
    if (n == 0) {
        a->len = 1;
        a->limbs[0] = 0;
        return;
    }
    a->len = 0;
    while (n > 0) {
        a->limbs[a->len++] = (uint32_t)(n % BIGINT_BASE);
        n /= BIGINT_BASE;
    }
}

static void bu_copy(BigUint *dst, const BigUint *src) {
    dst->len = src->len;
    memcpy(dst->limbs, src->limbs, (size_t)src->len * sizeof(uint32_t));
}

static void bu_mul_small(BigUint *a, uint32_t k) {
    if (k == 0) {
        a->len = 1;
        a->limbs[0] = 0;
        return;
    }
    if (k == 1) return;
    uint64_t carry = 0;
    for (int i = 0; i < a->len; i++) {
        uint64_t v = (uint64_t)a->limbs[i] * (uint64_t)k + carry;
        a->limbs[i] = (uint32_t)(v % BIGINT_BASE);
        carry = v / BIGINT_BASE;
    }
    while (carry > 0) {
        a->limbs[a->len++] = (uint32_t)(carry % BIGINT_BASE);
        carry /= BIGINT_BASE;
    }
    bu_trim(a);
}

static void bu_mul_pow2(BigUint *a, int n) {
    while (n > 0) {
        int step = n > 28 ? 28 : n;
        bu_mul_small(a, 1U << (unsigned)step);
        n -= step;
    }
}

static void bu_mul_pow10(BigUint *a, int n) {
    static const uint32_t pow10_small[9] = {
        1U, 10U, 100U, 1000U, 10000U, 100000U, 1000000U, 10000000U, 100000000U
    };
    if (n <= 0) return;
    if (a->len == 1 && a->limbs[0] == 0) return;
    int k9 = n / 9;
    int rem = n % 9;
    if (rem > 0) {
        bu_mul_small(a, pow10_small[rem]);
    }
    if (k9 > 0) {
        memmove(a->limbs + k9, a->limbs, (size_t)a->len * sizeof(uint32_t));
        memset(a->limbs, 0, (size_t)k9 * sizeof(uint32_t));
        a->len += k9;
    }
}

static int bu_cmp(const BigUint *a, const BigUint *b) {
    if (a->len != b->len) return a->len < b->len ? -1 : 1;
    for (int i = a->len - 1; i >= 0; i--) {
        if (a->limbs[i] != b->limbs[i]) {
            return a->limbs[i] < b->limbs[i] ? -1 : 1;
        }
    }
    return 0;
}

static void bu_sub_inplace(BigUint *a, const BigUint *b) {
    int64_t borrow = 0;
    for (int i = 0; i < a->len; i++) {
        int64_t bi = (i < b->len) ? (int64_t)b->limbs[i] : 0;
        int64_t d = (int64_t)a->limbs[i] - bi - borrow;
        if (d < 0) {
            a->limbs[i] = (uint32_t)(d + (int64_t)BIGINT_BASE);
            borrow = 1;
        } else {
            a->limbs[i] = (uint32_t)d;
            borrow = 0;
        }
    }
    bu_trim(a);
}

void keel_format_float(double f, char *buf, size_t buf_cap) {
    if (isnan(f)) {
        snprintf(buf, buf_cap, "NaN");
        return;
    }
    if (isinf(f)) {
        snprintf(buf, buf_cap, "%s", f > 0.0 ? "+inf" : "-inf");
        return;
    }
    if (f == 0.0) {
        uint64_t zbits = 0;
        memcpy(&zbits, &f, sizeof(uint64_t));
        snprintf(buf, buf_cap, "%s", (zbits >> 63) ? "-0." : "0.");
        return;
    }

    const char *sign = f < 0.0 ? "-" : "";
    double abs_f = fabs(f);
    uint64_t bits = 0;
    memcpy(&bits, &abs_f, sizeof(uint64_t));
    int raw_exp = (int)((bits >> 52) & 0x7ffULL);
    uint64_t frac = bits & ((1ULL << 52) - 1ULL);
    uint64_t mant = (raw_exp == 0) ? frac : ((1ULL << 52) | frac);
    int e2 = (raw_exp == 0) ? -1074 : (raw_exp - 1075);

    int exp10 = (int)floor(log10(abs_f));
    int p10 = 11 - exp10;

    BigUint num, den, den12, den11, rem, twice_r;
    bu_from_u64(&num, mant);
    bu_from_u64(&den, 1ULL);

    if (e2 >= 0) bu_mul_pow2(&num, e2);
    else bu_mul_pow2(&den, -e2);

    if (p10 >= 0) bu_mul_pow10(&num, p10);
    else bu_mul_pow10(&den, -p10);

    for (;;) {
        bu_copy(&den12, &den);
        bu_mul_pow10(&den12, 12);
        if (bu_cmp(&num, &den12) >= 0) {
            exp10++;
            bu_mul_small(&den, 10U);
        } else {
            break;
        }
    }
    for (;;) {
        bu_copy(&den11, &den);
        bu_mul_pow10(&den11, 11);
        if (bu_cmp(&num, &den11) < 0) {
            exp10--;
            bu_mul_small(&num, 10U);
        } else {
            break;
        }
    }

    /* den11 already equals den * 10^11 from loop exit */
    bu_copy(&rem, &num);
    uint64_t q = 0;
    for (int i = 0; i <= 11; i++) {
        if (i > 0) bu_mul_small(&rem, 10U);
        uint32_t d = 0;
        while (bu_cmp(&rem, &den11) >= 0) {
            bu_sub_inplace(&rem, &den11);
            d++;
        }
        q = q * 10ULL + (uint64_t)d;
    }

    bu_copy(&twice_r, &rem);
    bu_mul_small(&twice_r, 2U);
    int cmp_half = bu_cmp(&twice_r, &den11);
    if (cmp_half > 0 || (cmp_half == 0 && (q & 1ULL) == 1ULL)) {
        q++;
    }

    const uint64_t ten12 = 1000000000000ULL;
    const uint64_t ten11 = 100000000000ULL;
    if (q == ten12) {
        q = ten11;
        exp10++;
    }

    char raw_digits[32];
    snprintf(raw_digits, sizeof(raw_digits), "%" PRIu64, q);
    size_t mlen = strlen(raw_digits);
    while (mlen > 1 && raw_digits[mlen - 1] == '0') {
        mlen--;
    }
    raw_digits[mlen] = '\0';

    if (exp10 < -4 || exp10 >= 12) {
        char e_sign = exp10 >= 0 ? '+' : '-';
        int e_abs = exp10 >= 0 ? exp10 : -exp10;
        if (mlen == 1) {
            snprintf(buf, buf_cap, "%s%ce%c%02d", sign, raw_digits[0], e_sign, e_abs);
        } else {
            snprintf(buf, buf_cap, "%s%c.%se%c%02d", sign, raw_digits[0], raw_digits + 1, e_sign, e_abs);
        }
    } else if (exp10 < 0) {
        int zeros = -exp10 - 1;
        char zbuf[16];
        for (int i = 0; i < zeros; i++) zbuf[i] = '0';
        zbuf[zeros] = '\0';
        snprintf(buf, buf_cap, "%s0.%s%s", sign, zbuf, raw_digits);
    } else if ((size_t)(exp10 + 1) >= mlen) {
        int zeros = (exp10 + 1) - (int)mlen;
        char zbuf[16];
        for (int i = 0; i < zeros; i++) zbuf[i] = '0';
        zbuf[zeros] = '\0';
        snprintf(buf, buf_cap, "%s%s%s.", sign, raw_digits, zbuf);
    } else {
        int split = exp10 + 1;
        snprintf(buf, buf_cap, "%s%.*s.%s", sign, split, raw_digits, raw_digits + split);
    }
}
