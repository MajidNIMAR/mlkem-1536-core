# R1 PKE source/model contract: scalar codecs and conditional composition

## The exact theorem being advanced

Fix the pinned `dev_kem.rs`, `engine_poly.rs`, public scalar NTT reader,
KEM control model and reader, and the complete local EasyCrypt PKE/codec
dependency set listed in `RESULT.json`: `R1_Ring`, `R1_PKE_Algebra`,
`R1_ByteCodec`, `R1_Quantize`, `R1_RingCodec`, `R1_VectorCodec`,
`R1_PolyCompression`, `R1_MessageCodec`, and
`R1_PKE_Codec_Semantics`. The file hashes pin these definitions; the
capsule does not replay their EasyCrypt proofs or their external library
dependencies. Interpret the two Rust source files by their ordinary value
semantics. For a matrix seed `rho`, assume
that each of the 36 addressed SHAKE128 rejection streams returns the 256
accepted values needed by `uniform`. Define the otherwise abstract
EasyCrypt interfaces `kg_expand`, `uniform_poly` and `noise_poly`
*extensionally* to be the values produced by the corresponding source
roles `KG`, `A` and `N` on the same input bytes. This definition does not
assert any random-oracle law or cryptographic property of fixed SHA3/SHAKE.

Subject to that interpretation and the faithful source-to-mathematics
transcriptions named below, the deterministic PKE algorithms have the
following **functional** correspondence for every 32-byte `d`, 32-byte
encryption seed `S`, 32-byte message `m`, every well-formed canonical
public and private PKE key, and every ciphertext of the fixed length:

```text
pke_keygen_into(d)          = kg_total(d),  including encoded s and ek
pke_encrypt_into(ek,m,S)    = enc_total(S,ek,m)
pke_decrypt_into(sk,c)      = decrypt_total(sk,c).
```

The equalities compare byte encodings at the public/private/ciphertext
boundaries and mathematical coefficients internally. KeyGen and Encrypt
are partial if an addressed matrix stream never provides 256 accepted
values; no probability for that event is inferred here. For a generated
key whose KeyGen completes, encryption reuses the same 36 public streams.
The theorem does **not** make a totality claim for arbitrary imported
matrix seeds.

## Scalar quotient and quantizers

Put `B=2^32`, `q=7681`, `A=floor(B/q)=559167`. The checker verifies
`B=Aq+5569`, with `0<5569<q`. Partition `[0,B)` into the 559,168
quotient intervals `[kq,min((k+1)q-1,B-1)]`. Since
`e(x)=floor(xA/B)` is monotone, checking its two endpoints in each
interval proves `k-1 <= e(x) <= k` for every `u32` input in that
interval. Thus `r=x-e(x)q` is in `[0,2q)`, and `e(x)q<=x<B`; no source
`u32` subtraction or multiplication overflows. The Rust quotient
correction is `e+1-(r.wrapping_sub(q)>>31)`. The checker exhausts the
15,362 possible `r` values and confirms that the correction is `e`
when `r<q`, or `e+1` when `r>=q`. Therefore `quotient(x)=floor(x/q)`
for every `u32` input, not just for the compression inputs.

For `w=5` or `1`, the source `compress(x,w)` forms
`(2^w x+floor(q/2))`, applies that exact quotient and masks by
`2^w-1`. For every canonical `0<=x<q`, the numerator is below `B`.
Masking is reduction modulo `2^w`, so this equals the defined
`R1_Quantize.compress5/1`. Source `decompress(y,w)` computes
`floor((yq+2^(w-1))/2^w)` without overflow for every
`0<=y<2^w`; this is the corresponding defined EasyCrypt operator.
The checker also exhausts the `7681` canonical inputs for both widths
and every compressed symbol. These exhaustive checks are controls of
the scalar formula; the interval proof establishes the all-`u32`
quotient result.

## Bit serialization and message positions

For a width `w` and coefficient index `j`, source `pack_into` writes
the `k`th low-order bit of coefficient `j` at global position
`b=jw+k`. For `0<=j<256` and `0<=k<w`, this is a bijection onto
`[0,256w)`. `bytes.fill(0)` precedes the OR writes; no two source
positions collide. `unpack_coefficient` reads precisely these positions
and sums `bit<<k`. For any coefficient in `[0,2^w)`, this reconstructs
the original value. The checker verifies the bijection for widths
13, 5 and 1 and every scalar value in each range. The EasyCrypt
`ByteEncode/ByteDecode` operations use the same low-order bit ordering
at the pinned widths. Consequently packing and unpacking agree for
**every** 256-coefficient array, by independence of its bit positions.
For an arbitrary decoded 13-bit coefficient, source
`decode_polynomial_into` applies `reduce_once`; the public scalar reader
checks its full input domain, so the resulting ring coefficient is
`value mod q`, matching `R1_RingCodec.decode_poly`.

The 256 message bit indices `i` map bijectively to byte `i/8` and bit
`i%8`. Source `message_poly_into` uses `decompress(.,1)` on each bit,
and `recover_message_into` uses `compress(.,1)` followed by OR into
the same disjoint byte positions. These formulas agree with the
defined `R1_MessageCodec` operators under the pinned bit convention.

## PKE composition

The public [scalar NTT proof](../c01_rust_ntt/PROOF.md)
establishes, under its declared source transcription, that the pinned
forward/pointwise/inverse path computes each negacyclic ring product
and any six-term sum. The scalar reduction contract covers the source
`Polynomial::add_assign` and `subtract_assign`, since their inputs
remain canonical and the intermediate lies in `[0,2q)`.

In `pke_keygen_into`, `KG(d)` supplies `(rho,sigma)`, nonces `0..5`
yield `s`, nonces `6..11` yield `e`, and the six matrix products at
`A[i,j]` form `t=As+e`. The bit contract gives exactly `encode_vector s`
and `encode_vector t`; `rho` is appended. This is `kg_total`.

In `pke_encrypt_into`, seed nonces `0..5`, `6..11` and `12` give
`r,e1,e2`. The source's transposed addresses `A[j,i]` form
`u=A^T r+e1`, and the second six-product sum forms
`v=t^T r+e2+message_poly(m)`. The source writes exact canonical `u`
and the 5-bit encoding of the compressed `v`, hence `enc_total`.

In `pke_decrypt_into`, the source decodes `s` and every 13-bit `u`
coefficient modulo `q`, decompresses the 5-bit `v`, computes the same
six-product `s^T u`, subtracts it from `v`, then recovers 256 bits.
This is `decrypt_total`, including for noncanonical ciphertext `u`
bytes, because both models reduce their decoded coefficients modulo
`q`. The subsequent KEM re-encryption and full ciphertext comparison
belong to the separate `R1_KEM_Control` wrapper contract.

## Deterministic KEM wrapper corollary

For a completed `keygen_internal(d,z)`, source `hash_public` is the
32-byte output of `SHA3-256(TAG || "H\\0" || ek)`. Source `derive_into`
with `"G\\0"` is the 64-byte output of
`SHA3-512(TAG || "G\\0" || m || H(ek))`, split into a 32-byte key and
a 32-byte encryption seed. Source `xof_into` with `"J\\0"` is the
32-byte output of `SHAKE256(TAG || "J\\0" || z || c)`. The KEM control
model declares `hash_publickey`, `derive_g` and `reject_j` as abstract
operators. Define each extensionally to those **same source outputs**,
with the same fixed input lengths and bytes. This is an interpretation
of declared interfaces, not an independence or pseudorandomness claim.

The public KEM source reader verifies the exact order and byte offsets
of the three wrappers. Under the PKE correspondence above and ordinary
value semantics for the source `ct_eq` and `ct_assign` dependency calls:

```text
keygen_internal(d,z)       = R1_KEM_Control.keygen(d,z)
encaps_internal(ek,m)      = R1_KEM_Control.encapsulate(ek,m)
decapsulate(dk,c)          = R1_KEM_Control.decapsulate(dk,c)
```

for a generated `dk` and a fixed-length `c`, including the rejection
response for an unequal re-encryption. The third equality also holds
for a key accepted by `DecapsulationKey::from_bytes` if its decoded
components meet the model's canonicality and stored-hash conditions.
It concerns deterministic internals; the OS entropy provider, error
paths and ownership/erasure are outside this equality.

The tag and six role labels are source-pinned. `KG` takes `d` and the
single rank byte `6`; `A` takes `rho,i,j`; `N` takes a 32-byte seed and
one nonce. The proof uses the exact nonce schedules from the PKE model.
It makes no claim that fixed SHA3/SHAKE satisfy the random-oracle or PRF
premises of the security argument.

## What is and is not machine-checked

`verify.py` pins all named local sources, reruns the public NTT reader
and the KEM **source-shape** reader, proves the reciprocal quotient by
an endpoint argument with exhaustive correction, and checks bit-position
bijections and all canonical scalar quantizer inputs. It does not invoke
EasyCrypt or SMT, nor claim to replay any published EasyCrypt/SMT result.
The paragraph-by-paragraph matching of the
Rust loops and KEM wrappers to the mathematical expressions above remains
a **manual source transcription**; no Rust semantics theorem has been imported
into EasyCrypt. The SHA3/SHAKE role outputs are matched by definition,
not proven pseudorandom. No emitted binary, timing property,
IND-CCA advantage or C01 closure follows.
