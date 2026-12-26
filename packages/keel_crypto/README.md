# keel_crypto

Pure-Keel cryptographic primitives with zero external or FFI dependencies.

## Features

- **Constant-Time Equality**
  - `ct_eq(a: Bytes, b: Bytes) -> Bool / {}` — XOR-accumulating comparison with no early return on byte mismatch.
- **SHA-256 (FIPS 180-4)**
  - `sha256(data: Bytes) -> Bytes / {}`
  - `sha256_hex(data: Bytes) -> String / {}`
  - `sha256_str(s: String) -> String / {}`
  - Incremental `Sha256Hasher` via `sha256_hasher()` with `update(Bytes)`, `update_str(String)`, `finalize() -> Bytes`, `finalize_hex() -> String`, and `reset()`.
- **HMAC-SHA256 (RFC 2104 / RFC 4231)**
  - `hmac_sha256(key: Bytes, msg: Bytes) -> Bytes / {}`
  - `hmac_sha256_hex(key: Bytes, msg: Bytes) -> String / {}`
  - `hmac_sha256_verify(key: Bytes, msg: Bytes, mac: Bytes) -> Bool / {}` (uses `ct_eq`)
- **PBKDF2-HMAC-SHA256 (RFC 2898 / RFC 6070)**
  - `pbkdf2_hmac_sha256(password: Bytes, salt: Bytes, iterations: Int, dk_len: Int) -> Result[Bytes, String] / {}`
- **BLAKE2b (RFC 7693)**
  - `blake2b_256(data: Bytes) -> Bytes / {}`
  - `blake2b_256_hex(data: Bytes) -> String / {}`
  - `blake2b_512(data: Bytes) -> Bytes / {}`
  - `blake2b_512_hex(data: Bytes) -> String / {}`
  - `blake2b_keyed(key: Bytes, data: Bytes, out_len: Int) -> Result[Bytes, String] / {}`

## Usage

```keel
import package keel_crypto

pub fn example() -> Bool / Mut {
  let digest = keel_crypto.sha256_str("abc")
  let h = keel_crypto.sha256_hasher()
  h.update(b"ab")
  h.update(b"c")
  let mac = keel_crypto.hmac_sha256(b"key", b"message")
  let b2 = keel_crypto.blake2b_256_hex(b"abc")
  digest == h.finalize_hex() && keel_crypto.hmac_sha256_verify(b"key", b"message", mac) && b2.byte_len() == 64
}
```

## Verification

```powershell
$env:KEEL_STD_DIR = "std"
$env:KEEL_RUNTIME_DIR = "runtime\native"
keel test --project packages/keel_crypto
```
