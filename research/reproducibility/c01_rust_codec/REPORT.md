# C01 — PKE codec and source-model refinement, 20 December 2026

Status: `CONDITIONAL_SOURCE_MODEL_PKE_REFINEMENT; C01_CONCRETE_OPEN`.

The source-pinned checker passes on the current R1 tree. It proves the
reciprocal quotient for every `u32` by 559,168 endpoint intervals and an
exhaustive 15,362-value correction, checks all canonical 5-bit and 1-bit
quantizer inputs, and checks 4,864 serialization bit positions. It pins
the nine local EasyCrypt PKE, algebra and codec files required by the
composition and invokes the existing public scalar NTT reader and public
KEM source-shape reader. It does not rerun EasyCrypt or SMT.

The attached paper proof composes these contracts with the pinned
EasyCrypt PKE definitions. For every deterministic input within the
declared domain, PKE KeyGen/Encrypt/Decrypt agree **in the faithfully
transcribed source model**, when the abstract KG/A/N role outputs are
set equal to the corresponding source outputs and all addressed matrix
streams terminate. The deterministic KEM KeyGen/Encaps/Decaps wrapper
corollary follows when H/G/J are interpreted as their same tagged source
outputs and the byte-selection dependency has its ordinary value
semantics. These are functional, conditional source-model statements,
not cryptographic probability bounds.

The residual gates are exact: a formal Rust-to-EasyCrypt refinement of
the complete PKE control flow, emitted-binary equivalence if claimed,
fixed-function security and seeded correction bounds, and the full
resource-matched IND-CCA reduction. Existing EasyCrypt functions do not
make those gates disappear. The engine code, parameters and formats are
unchanged. **C01 remains open.**

Replay from the `NIST` root:

```text
python -I -S -B research/reproducibility/c01_rust_codec/verify.py
```
