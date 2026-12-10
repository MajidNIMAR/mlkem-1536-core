# R1 KEM control model and source check

This package checks a limited functional link between the R1 KEM control
flow and the [formal PKE/codec model](../c01_fo/README.md). It does not
prove Rust/EasyCrypt or binary equivalence, IND-CCA security, or properties
of fixed SHA3/SHAKE. **Concrete C01 remains open.**

`R1_KEM_Control.ec` defines KeyGen, Encaps and Decaps over the mathematical
R1 PKE. Its lemmas cover honest key binding, canonicality of generated
ciphertext rows, rejection when the serialized `u` component is outside
the canonical codec image, and key agreement under an explicit PKE
decryption-correctness premise. `Audit_R1_KEM_Control.ec` imports these
statements separately. The public [FO replay](../c01_fo/README.md)
compiles both files from pinned dependencies with `-no-eco`.

`verify.py` pins the exact Rust source and R1 specification, checks a
restricted source shape and operation order, then uses Z3 to prove 30
bitvector obligations for every 13-byte group of the canonicality
validator. `countercheck.py` provides a separate finite transcription
check. The Z3 formulas are manually transcribed from pinned source; this
is a declared trust boundary, not a Rust parser or compiler proof.

## Source check on Windows

Use Python 3.13 x64 and `z3-solver==4.13.4.0` in a temporary directory.
The expected Windows x64 wheel SHA-256 is
`fafb65d7bb04db93e4a46f4357042fd53b420b412db66f0a0053612ed15024ca`.
From the repository root, after installing that pinned wheel under
`D:\CodexData\scratch\c01-kem-z3`:

```powershell
python -I -S -B research/reproducibility/c01_kem_control/verify.py --z3-path D:\CodexData\scratch\c01-kem-z3 verify
python -I -S -B research/reproducibility/c01_kem_control/countercheck.py
```

The dedicated CI job installs and verifies the pinned wheel before running
these commands. `RESULT.json` records the source hashes, solver version
and named obligations. Neither these checks nor the EasyCrypt import
establish a probability of KEM decryption failure, a security level or
the behavior of all compiled Rust paths.
