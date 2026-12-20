# R1 matrix game coupling — public scoped replay

This package records a conditional, classical one-honest-key comparison
between the mathematical 512-candidate matrix sampler and the unbounded
matrix sampler used by the current Rust source. The [argument](PROOF.md)
shows equality of the challenger's **API-output transcripts** whenever
each of the honest key's 36 matrix streams accepts 256 candidates in its
first 512 pairs. In the two-world advantage convention, replacing the
sampler costs at most `2 epsilon_A,fixed` for the one honest key, regardless
of the number of adaptive Decaps calls.

The [source-pinned reader](verify.py) checks the source, specification,
SHA3/SHAKE dependency versions and the tracked Rust vector corpus. It
recomputes the 36 SHAKE128 streams for each of 1,000 archived synthetic
seeds, compares archived `rho` values and `A[0,0]` rows, and checks three
boundary cases. The frozen [result](RESULT.json) records the observed
counts and source hashes. From the repository root, with Python's standard
library:

```text
python -I -S -B research/reproducibility/c01_matrix_game/verify.py verify
```

The finite corpus does **not** bound `epsilon_A,fixed` for fixed SHA3/SHAKE.
The ideal independent-stream tail in the [sampler package](../c01_sampler/README.md)
does not transfer to those fixed functions. The argument assumes completed
source-game semantics, does not prove binary equivalence or equality of
timing and resource traces, and gives no IND-CCA security level. The
[report](REPORT.md) states the exact tested scope. **Concrete C01 remains
open; R1 is experimental.**
