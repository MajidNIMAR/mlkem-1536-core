# R1 fixed matrix: one-key game coupling and the exact missing premise

## Objects and scope

Fix the current `dev_kem.rs` source, SHA-256
`8c4a307103bb1338344986e2426c1ae5d8b04a5bcd614a2842b99dec495c0a28`.
Also fix `engine_poly.rs`, SHA-256
`3de875c98b9dfd2d511d3774d263da24fdcfe03e917a90bbb6bcadd540a175b0`:
`Polynomial::fill_with` invokes the callback once for each index
`0..255` in ascending order. `Cargo.lock`, SHA-256
`ad9f28bdd7332407c054eed738e782a81e60f0c5180022e8b173fb2987f70cb3`,
pins the Rust SHA3/SHAKE crates; the crate manifest is pinned as well.
This source pin identifies dependencies but does **not** prove their
semantics or certify the emitted binary. Equality with `hashlib`'s SHAKE128
in the finite control is a tested correspondence, not a universal proof.
Let `KG(d)` be the exact SHA3-512 call in that source and let `rho(d)` be
its first 32 output bytes. For each `i,j in {0,...,5}`, define the infinite
SHAKE128 byte stream

```
S(d,i,j) = SHAKE128(TAG || "A\0" || rho(d) || byte(i) || byte(j)).
```

Read this stream as successive disjoint little-endian pairs and mask each
pair with `8191`. The unbounded source `uniform` keeps the first 256 values
strictly below `7681`. Define `Good512(d)` to mean that each of the 36
streams has at least 256 accepted pairs among its first 512 pairs. This
event is decidable for every `d` from exactly 36,864 SHAKE128 output bytes.

The source's loop is unbounded; this dossier makes no totality assertion for
the complement of `Good512`. The public
[`R1_Matrix_Cap.ec`](../c01_sampler/R1_Matrix_Cap.ec) theorem equates the
bounded row to the first 256 accepted candidates when its prefix suffices.
The argument below applies that prefix property to one honest-key game and
adds a finite source/corpus control. It is not a Rust semantic or binary
equivalence proof.

## Lemma 1: prefix equality

For every `d` satisfying `Good512(d)`, the 256 coefficients returned by
every terminating `uniform(rho(d),i,j)` call equal the 256 coefficients of
the 512-candidate capped model. They do so independently of the bytes
after the first 1024 in each stream.

Proof: the source examines candidate pairs in order and increments the
output position only for an accepted value. By `Good512`, the 256th
accepted value occurs by pair 512. The source stops exactly at that pair.
The capped model makes the same decisions on the same prefix; later bytes
are never read. This argument applies separately to all 36 addresses.
It is the operational interpretation of the prior prefix-stability
lemma, conditional on the pinned Rust statements having the usual Rust
semantics and the dependency implementing SHAKE128 as specified. □

## Lemma 2: one honest-key adaptive transcript

Consider two **classical single-honest-key R1 challenger** implementations,
one using the source's unbounded matrix routine and the other using the
512-candidate capped routine for challenger calls on the honest key's
`rho`. In the capped implementation, define a distinct abort response
when `Good512(d)` fails. Couple the same `d,z`, encapsulation randomness,
challenge bit, fixed primitive functions and adversary random tape.
Conditioned on `Good512(d)`, the two **API-output transcripts** agree,
including all adaptive Decaps responses before and after the challenge.
The theorem does not equate elapsed time, memory use, permutation-call
counts, side channels or other resource traces: the source rereads the
same public matrix streams on each encryption.

Proof: both key generators use the same `rho(d)` and, by Lemma 1, all 36
matrix polynomials. Thus they yield the same honest key. Any subsequent
honest-key encryption or re-encryption uses the same fixed `rho` and the
same 36 deterministic streams, even if called repeatedly. PKE decryption
does not call `uniform`. Hence the next challenger response is identical
for equal prior transcripts and equal coupled randomness. Induction over
the adversary's finite sequence of queries gives equality, including
its adaptively selected queries and API observations. An adversary's own computations on other
public keys are unchanged by this challenger-only replacement and are
included in its resource budget. □

Let `epsilon_A,fixed = Pr_{d <- U({0,1}^256)}[not Good512(d)]`. For each
challenge bit `b`, if the unbounded game has a well-defined completed
semantics, Lemma 2 gives

```
|Pr[Win_b in source game] - Pr[Win_b in capped game]| <= epsilon_A,fixed.
```

For the convention `Adv = |Pr[Win_1]-Pr[Win_0]|`, replacing both worlds
costs **at most `2 epsilon_A,fixed`** by the triangle inequality. This is
one honest-key event; it is **not multiplied by the number of adaptive
Decaps or re-encryptions**. The execution cost still pays for each repeated
matrix read; this probability coupling does not bound those resources.

## The exact fixed-function gap

The missing probability is precisely the finite-population fraction

```
epsilon_A,fixed = 2^-256 * |{d in {0,1}^256 : not Good512(d)}|.
```

No numerical upper bound useful to C01 follows from the present evidence.
The ideal-stream calculation

```
36 * Pr[Binomial(512, 7681/8192) < 256] < 2^-539
```

uses independent uniform candidate streams; it is **not** a bound for
fixed SHA3-512 followed by fixed SHAKE128. For a public `rho` chosen by
an adversary, the cap event is deterministic for that `rho` and the
honest-key average above does not apply. If the original unbounded loop
does not terminate on some seed, the usual probability distribution for
the unmodified source game also requires a declared termination or
abort semantics; the coupling cannot itself supply it.

This capsule establishes an exact conditional game replacement and
points to the remaining fixed-function/totality obligation. It does not
bound the challenge key, the PKE assumptions, adaptive extraction or
the fixed SHA3/SHAKE security terms. C01 remains open.
