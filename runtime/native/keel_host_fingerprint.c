#include "keel_rt_internal.h"
#include "keel_host_internal.h"

#ifndef __wasi__
/* RFC 7693 unkeyed BLAKE2b with 32-byte digest (matches compiler/support/blake256.keel). */
static const uint64_t b2b_iv[8] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
    0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
    0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

static const uint8_t b2b_sigma[10][16] = {
    { 0, 1, 2, 3, 4, 5, 6, 7, 8, 9,10,11,12,13,14,15},
    {14,10, 4, 8, 9,15,13, 6, 1,12, 0, 2,11, 7, 5, 3},
    {11, 8,12, 0, 5, 2,15,13,10,14, 3, 6, 7, 1, 9, 4},
    { 7, 9, 3, 1,13,12,11,14, 2, 6, 5,10, 4, 0,15, 8},
    { 9, 0, 5, 7, 2, 4,10,15,14, 1,11,12, 6, 8, 3,13},
    { 2,12, 6,10, 0,11, 8, 3, 4,13, 7, 5,15,14, 1, 9},
    {12, 5, 1,15,14,13, 4,10, 0, 7, 6, 3, 9, 2, 8,11},
    {13,11, 7,14,12, 1, 3, 9, 5, 0,15, 4, 8, 6, 2,10},
    { 6,15,14, 9,11, 3, 0, 8,12, 2,13, 7, 1, 4,10, 5},
    {10, 2, 8, 4, 7, 6, 1, 5,15,11, 9,14, 3,12,13, 0}
};

static uint64_t b2b_rotr64(uint64_t x, unsigned n) {
    return (x >> n) | (x << (64u - n));
}

static uint64_t b2b_load64_le(const uint8_t *p) {
    return ((uint64_t)p[0]) |
           ((uint64_t)p[1] << 8) |
           ((uint64_t)p[2] << 16) |
           ((uint64_t)p[3] << 24) |
           ((uint64_t)p[4] << 32) |
           ((uint64_t)p[5] << 40) |
           ((uint64_t)p[6] << 48) |
           ((uint64_t)p[7] << 56);
}

static void b2b_g(uint64_t v[16], int a, int b, int c, int d, uint64_t x, uint64_t y) {
    v[a] = v[a] + v[b] + x;
    v[d] = b2b_rotr64(v[d] ^ v[a], 32u);
    v[c] = v[c] + v[d];
    v[b] = b2b_rotr64(v[b] ^ v[c], 24u);
    v[a] = v[a] + v[b] + y;
    v[d] = b2b_rotr64(v[d] ^ v[a], 16u);
    v[c] = v[c] + v[d];
    v[b] = b2b_rotr64(v[b] ^ v[c], 63u);
}

void keel_b2b_init(KeelBlake2b256 *st) {
    for (int i = 0; i < 8; i++) st->h[i] = b2b_iv[i];
    st->h[0] ^= 0x01010020ULL; /* fanout=1, depth=1, keylen=0, outlen=32 */
    st->t0 = 0;
    st->t1 = 0;
    st->buflen = 0;
}

static void b2b_add_counter(KeelBlake2b256 *st, uint64_t inc) {
    st->t0 += inc;
    if (st->t0 < inc) st->t1++;
}

static void b2b_compress(KeelBlake2b256 *st, const uint8_t block[128], uint64_t f0) {
    uint64_t m[16];
    uint64_t v[16];
    for (int i = 0; i < 16; i++) m[i] = b2b_load64_le(block + i * 8);
    for (int i = 0; i < 8; i++) v[i] = st->h[i];
    for (int i = 0; i < 8; i++) v[i + 8] = b2b_iv[i];
    v[12] ^= st->t0;
    v[13] ^= st->t1;
    v[14] ^= f0;
    for (int r = 0; r < 12; r++) {
        const uint8_t *s = b2b_sigma[r % 10];
        b2b_g(v, 0, 4,  8, 12, m[s[ 0]], m[s[ 1]]);
        b2b_g(v, 1, 5,  9, 13, m[s[ 2]], m[s[ 3]]);
        b2b_g(v, 2, 6, 10, 14, m[s[ 4]], m[s[ 5]]);
        b2b_g(v, 3, 7, 11, 15, m[s[ 6]], m[s[ 7]]);
        b2b_g(v, 0, 5, 10, 15, m[s[ 8]], m[s[ 9]]);
        b2b_g(v, 1, 6, 11, 12, m[s[10]], m[s[11]]);
        b2b_g(v, 2, 7,  8, 13, m[s[12]], m[s[13]]);
        b2b_g(v, 3, 4,  9, 14, m[s[14]], m[s[15]]);
    }
    for (int i = 0; i < 8; i++) st->h[i] ^= v[i] ^ v[i + 8];
}

void keel_b2b_update(KeelBlake2b256 *st, const uint8_t *data, size_t len) {
    while (len > 0) {
        if (st->buflen == 128) {
            b2b_add_counter(st, 128u);
            b2b_compress(st, st->buf, 0);
            st->buflen = 0;
        }
        size_t take = 128u - st->buflen;
        if (take > len) take = len;
        memcpy(st->buf + st->buflen, data, take);
        st->buflen += take;
        data += take;
        len -= take;
    }
}

void keel_b2b_final_hex(KeelBlake2b256 *st, char out_hex[65]) {
    static const char digits[17] = "0123456789abcdef";
    b2b_add_counter(st, (uint64_t)st->buflen);
    if (st->buflen < 128u) memset(st->buf + st->buflen, 0, 128u - st->buflen);
    b2b_compress(st, st->buf, UINT64_MAX);
    for (int i = 0; i < 32; i++) {
        uint8_t byte = (uint8_t)((st->h[i / 8] >> (8 * (i % 8))) & 0xffu);
        out_hex[i * 2] = digits[byte >> 4];
        out_hex[i * 2 + 1] = digits[byte & 0x0fu];
    }
    out_hex[64] = '\0';
}
#endif /* !__wasi__ */
