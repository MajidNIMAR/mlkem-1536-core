# R1 PKE codecs and conditional source-model refinement

This package checks the scalar quotient, quantizers and bit codecs used by
the R1 Rust engine, then states a **conditional functional correspondence**
between its deterministic PKE/KEM operations and the pinned EasyCrypt
models. The [proof argument](PROOF.md), [frozen result](RESULT.json) and
[report](REPORT.md) give the exact domain and remaining trust boundaries.

From the repository root, run with Python's standard library:

```text
python -I -S -B research/reproducibility/c01_rust_codec/verify.py
```

The checker pins both Rust source files, all nine local EasyCrypt PKE and
codec dependencies, and the public NTT and KEM control readers. It checks
the EasyCrypt text pins after normalizing CRLF to Git's LF representation;
Rust and Python source pins use their exact bytes. It checks
every `u32` quotient input through an interval argument, all canonical
inputs to the 5-bit and 1-bit quantizers, and the bit-position mapping for
all 256-coefficient arrays at widths 13, 5 and 1. It also reruns the public
NTT reader and checks the KEM wrapper source shape. These checks are
platform-independent and run in the Windows/Ubuntu CI matrix.

The full PKE loop correspondence is a manual source transcription under
explicit seed-stream and primitive-interface assumptions. This package
does not run EasyCrypt or SMT, prove complete Rust or binary semantics,
establish security of fixed SHA3/SHAKE, or bound IND-CCA advantage.
**Concrete C01 remains open; R1 is experimental.**
