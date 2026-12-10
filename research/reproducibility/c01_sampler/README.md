# R1 sampler: bounded mathematical model and byte conversion

This package specifies two narrow parts of R1's sampler: the conversion of
192 output bytes to CBD(3) coefficients, and a 1024-byte prefix of the
matrix rejection stream. It also checks the nonce schedule. The
[combined FO replay](../c01_fo/README.md) compiles the EasyCrypt modules
and their separate import audits with pinned tools and without `.eco`
proof caches. `sampler_control.py --verify` checks the pinned Rust source
shape, exact finite combinatorics and a separate set of byte conventions.

`R1_Sampler_Core.ec` proves range and length properties for the candidate,
acceptance, bounded row, CBD(3) conversion and nonce formulas.
`R1_Matrix_Cap.ec` proves that its bounded row equals the first 256
accepted candidates **if the 1024-byte prefix contains them**. Its
`xof_a_prefix` source is declared, and its zero-row fallback is a
mathematical totalization, not the unbounded Rust sampler.
`R1_Noise_Adapter.ec` defines `noise_poly` from a declared
`noise_bytes(seed, nonce)` and proves properties of that conversion.
`R1_PKE_Sampler_Semantics.ec` and `R1_FO_Sampler_Adapter.ec` form a
separate PKE/FO clone in which this noise conversion is defined. The
matrix sampler remains a declared interface in that clone.

The Python exact-arithmetic control derives an ideal-stream acceptance
probability of `7681/8192`, the CBD(3) multiplicities
`1,6,15,20,15,6,1`, and a union-bound interval between `2^-540` and
`2^-539` for 36 ideal rows to miss the
256-acceptance target within 512 candidates. Each row assumes
independent uniform candidates; the union bound does not require the
rows themselves to be independent. These are **ideal-stream** results.
They do not bound an event for the fixed SHAKE128 implementation.

From the repository root:

```text
python -I -S -B research/reproducibility/c01_sampler/sampler_control.py --verify
```

The EasyCrypt part uses the command in the
[FO replay guide](../c01_fo/README.md). `RESULT.json` records the source
pins and bounded checks. The SHAKE functions, the distribution of their
outputs, the uncapped sampler, the complete Rust-to-model and binary
equivalence, and the IND-CCA advantages remain open. **Concrete C01 is
open; R1 is experimental.**
