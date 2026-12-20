# Universal byte-conversion argument, scoped to pinned source

Let `B` be any 192-byte array returned to `noise_into`. Rust's pinned
`Poly::fill_with` calls its closure once for every `j` in `0..256`.
At index `j`, both the Rust closure and `R1_Sampler_Core.cbd3_coeff`
read exactly bits `6j` through `6j+5`, least significant bit first.
The 256 intervals are disjoint and concatenate to the full 1,536-bit
array. Their starting offsets inside a byte are exactly `0, 2, 4, 6`.
Thus a coefficient is a function of one offset and at most two adjacent
bytes; no other positions in `B` can affect it.

`check.py` exhausts all four offsets and all 65,536 ordered pairs of
byte values: 262,144 local cases. It evaluates the pinned Rust bit
expression, signed CBD(3) sum and wrapping `reduce_once`, separately
from an extraction of the six-bit word and the formal model's two
three-bit population counts. It requires the two canonical residues to
agree in every case. The finite enumeration covers every possible
local view at every `j`, so the equality holds for **every** possible
192-byte input, not merely for sampled seeds. The input to
`reduce_once` lies in `[7681-3, 7681+3]`; the pinned reduction source
is also checked against the formula enumerated here.

The pinned `R1_Seeded_Correction.poly_of_noise_bytes` constructs a ring
polynomial from these 256 canonical coefficients. The imported
`R1_RingCodec.of_coefficientsE` theorem states that each resulting
ring coefficient is the modular embedding of the corresponding integer.
Therefore, under the displayed source interpretation, the coefficient
array produced by Rust from any `B` represents the same ring polynomial
as the EasyCrypt CBD converter applied to `B`.

For each fixed 32-byte seed, the source calls `noise_into` at nonces
`0..5` and `6..11` during key generation, and at `0..5`, `6..11` and
`12` during encryption. The formal PKE uses the same schedule. Within
each seed the addresses are distinct; if the key and encryption seeds
coincide, corresponding addresses intentionally repeat. The checker
pins the source calls, rank-six loops and formal nonce definitions and
verifies the integer schedule. It does not claim independence for
outputs at distinct addresses.

The source also frames the `N` input as `TAG || "N\\0" || seed32 || nonce1`
and requests 192 bytes from SHAKE-256. This audit checks the framing
shape, not the security or distribution of SHAKE-256. The result is a
source-model functional contract. It does not prove a Rust compiler
semantics, a binary equivalence, a universal property of the upstream
SHAKE crate, or a C01 advantage bound.
