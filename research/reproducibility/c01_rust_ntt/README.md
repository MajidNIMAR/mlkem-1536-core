# R1 scalar NTT — public source-pinned replay

This package checks a mathematical transcription of the current R1 Rust
scalar NTT. It includes the [all-input scalar modular contract](PROOF.md),
the 256-by-256 forward and inverse matrix checks, root orthogonality,
and all 65,536 negacyclic basis products. The argument extends those
finite matrix checks to every canonical polynomial input by linearity
and bilinearity. The [frozen result](RESULT.json) and [report](REPORT.md)
record the checked scope.

From the repository root, with Python's standard library on Windows or
Linux:

```text
python -I -S -B research/reproducibility/c01_rust_ntt/verify.py
```

The verifier pins `engine_poly.rs`, `dev_kem.rs` and the R1 specification
by SHA-256. It checks all 559,168 quotient intervals covering every
`u32` input and exhausts the `reduce_once` input range, so the scalar
contract is public and independently replayable without the earlier
private Z3 capsule. It then checks the NTT matrices and basis products.
The same command runs in the main GitHub CI matrix on Windows and Ubuntu.

The Rust-to-Python transcription is a declared trust boundary. This
package does not establish a formal Rust semantics, binary equivalence,
correctness of all KEM operations, fixed SHA3/SHAKE security or an
IND-CCA advantage. **Concrete C01 remains open; R1 is experimental.**
