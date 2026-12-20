# R1 scalar NTT: a source-pinned mathematical contract

## Scope and trust boundary

The checker pins the exact production files `engine_poly.rs` and `dev_kem.rs`
and the R1 specification by SHA-256. It manually transcribes the pinned
bit reversal, public twiddle schedule and butterfly loops into arithmetic
modulo `q=7681`. The checker first establishes the scalar `product` and
`reduce_once` contract below, then verifies the finite matrices and root
identities. It does not interpret Rust syntax generally and does not
examine a compiled image.

## Public scalar contract

Put `B=2^32`, `q=7681`, `A=floor(B/q)=559167`. The checker verifies
`B=Aq+5569` with `0<5569<q`. For each quotient interval
`[kq,min((k+1)q-1,B-1)]`, it checks the reciprocal estimate
`floor(xA/B)` at both endpoints. Monotonicity then proves for **every**
`u32` input in that interval that `k-1 <= floor(xA/B) <= k`, where
`k=floor(x/q)`. The 559,168 intervals partition all `2^32` inputs.
Consequently `x-estimate*q` is nonnegative and below `2q` for every
`u32` input; the intermediate multiplication fits `u64`.

For all `0 <= y < 2q`, the checker transcribes the wrapping-subtraction
correction in `reduce_once` and compares its result with `y mod q`.
The `15,362` possibilities are exhausted. The maximum product of two
canonical `u16` coefficients is `(q-1)^2=58,982,400 < 2^32`, so the
source `product(a,b)` is multiplication modulo `q` for every pair of
canonical inputs. The source hash and the relevant scalar statements
are checked before these arithmetic claims are used.

## Linearity and the forward matrix

At every stage the two butterfly outputs are `low+twiddle*high` and
`low−twiddle*high` modulo `q`. The twiddles, loop limits and bit reversal
are public constants. The source's `black_box(twiddle)` is taken to
return its input value under the Rust API contract. Inductively, all
stage values remain canonical and the transform is a linear map over
`Z/7681Z`. Each `product`
receives canonical inputs; each butterfly `reduce_once` receives an integer
in `[0,2q)`. The public scalar contract above therefore applies at every
call.

Let `psi=4055`, `omega=psi²=5685`, and `n=256`. The exact root checks give
`psi^n=-1`, `omega^n=1`, and `omega` order `n`. The Rust `forward_into`
twists coefficient `a_j` by `psi^j` and then applies its forward transform.
For every one of the `256` basis vectors `e_j`, the checker computes all
`256` output coordinates and verifies the identity

```
F(e_j)_k = psi^j * omega^(j*k) mod q.
```

It checks `65,536` exact residue values. Linearity then establishes for
**every** canonical input polynomial `a`:

```
F(a)_k = sum_j a_j * psi^j * omega^(j*k) mod q.
```

The all-input conclusion follows from the verified basis matrix and the
linear source shape, not from random vector samples.

## Inverse and multiplication

For each frequency basis vector `e_k`, the checker transcribes
`inverse_into`, including `UNTWIST_SCALED`, and verifies all coordinates:

```
I(e_k)_i = n^-1 * psi^-i * omega^(-i*k) mod q.
```

This checks another `65,536` residue values. For each exponent difference
`d` modulo `n`, exact arithmetic verifies
`sum_{k=0}^{n-1} omega^(k*d) = n` if `d=0` and `0` otherwise. Thus
`I∘F` is the identity by orthogonality.

The checker also verifies all `65,536` pairs of basis exponents `i,j`:
with `r=(i+j) mod n`, the negacyclic sign is `-1` exactly when `i+j≥n`,
and `sign*psi^r=psi^(i+j)`, while `omega^r=omega^(i+j)`. Therefore
`F(x^i x^j)=F(x^i)F(x^j)` in `(Z/qZ)[X]/(X^n+1)`. Bilinearity extends this
to all polynomials. Since `I` is inverse to `F`, pointwise multiplication
followed by `inverse_into` computes the ring product for every pair of
canonical polynomials.

The pinned `multiply_add_assign` adds a pointwise product with reduction
after each term. Its prior value and its product are canonical, so the
sum lies in `[0,2q)`. Associativity modulo `q` and the linearity of
`I` establish that a six-term NTT accumulation computes the corresponding
sum of six negacyclic products. This applies to the source-pinned PKE
matrix/vector multiplication sites identified by the checker.

## Boundaries

This proves a universal *mathematical property of the faithfully
transcribed and source-pinned scalar NTT*, using the in-package scalar
modular-arithmetic check. The source pin and selected anchors
make a changed implementation fail closed; they are not a parser or a
formal semantics of Rust. The result does not prove that the compiler
emits the same computation, does not cover SHA3/SHAKE or serialization,
and gives no correction or IND-CCA probability. It closes only the
NTT-to-negacyclic-arithmetic obligation in the declared source model.
