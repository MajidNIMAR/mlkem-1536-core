# MLKEM-1536 Core

**Post-quantum KEM research and cryptographic engineering**

MLKEM-1536 Core is an open research and engineering project built around a working
Rust key encapsulation mechanism. It brings together a specified cryptographic
construction, polynomial arithmetic, key and secret management, independent
reference implementations, cryptanalysis and reproducible experiments.

The implemented construction is **`KEM1536-DEV-Q7681-R1`**: an **experimental** module-lattice
KEM with **six polynomials of 256 coefficients**. The project develops the
engine itself and preserves the reasoning, measurements and implementation
evidence needed to examine its evolution.

[Specification](docs/SPECIFICATION_DEV_Q7681_R1.md) ·
[Engine and API guide](docs/MOTEUR_KEM_R1.md) ·
[Research report](docs/RAPPORT_RECHERCHE.md) ·
[R2 selection protocol](docs/PROTOCOLE_SELECTION_R2.md) ·
[R2 sensitivity addendum](docs/ADDENDUM_SELECTION_R2_20261210.md) ·
[Native resistance study protocol](docs/ENGAGEMENT_ANALYSE_NATIVE_R2_20261210.md) ·
[Current status — C01 construction gates](docs/ETAT_RECHERCHE_C01.md) ·
[Conditional classical FO argument](docs/ARGUMENT_FO_CONDITIONNEL_R1.md) ·
[EasyCrypt FO and R1 replay](research/reproducibility/c01_fo/README.md) ·
[R1 matrix game coupling and replay](research/reproducibility/c01_matrix_game/README.md) ·
[R1 scalar NTT contract and replay](research/reproducibility/c01_rust_ntt/README.md) ·
[R1 PKE codec source-model check](research/reproducibility/c01_rust_codec/README.md) ·
[R1 Rust noise conversion check](research/reproducibility/c01_rust_noise/README.md) ·
[R1 KEM control and source check](research/reproducibility/c01_kem_control/README.md) ·
[R1 sampler model and replay](research/reproducibility/c01_sampler/README.md) ·
[Verification and test record](docs/TESTS_AND_EVIDENCE.md) ·
[Historical M15 research archive](docs/ETAT_RECHERCHE_M15.md) ·
[Frozen M15 Windows replay lot](research/reproducibility/m15/implementation/README.md) ·
[M10 engine and qualification](docs/M10_MOTEUR_ET_QUALIFICATION.md) ·
[M09 engine and qualification](docs/M09_MOTEUR_CONTRATS_ET_QUALIFICATION.md) ·
[M08 import study and delivery](docs/M08_IMPORTS_ET_VALIDATION.md) ·
[M07 memory and delivery study](docs/M07_MEMOIRE_ET_VALIDATION.md)

[![Main-branch checks](https://github.com/MajidNIMAR/mlkem-1536-core/actions/workflows/ci.yml/badge.svg?branch=main)](https://github.com/MajidNIMAR/mlkem-1536-core/actions/workflows/ci.yml)

## Project checkpoint — 20 December 2026

A renewed audit withdrew the historical QROM/RC1 completeness claim:
its full-oracle and prechallenge links were not established at the old
resource budget. A corrected ideal-oracle adapter and a prechallenge
coupling now pass sealed checks. A source-pinned paper composition and
exact-arithmetic replay recover a bound below the illustrative RC1
target **only if** a new, larger resource-indexed hardness premise H7′
holds, alongside the declared ideal-oracle and dispatch assumptions.
An internal counter-review found no new mismatch in that scope; it is
not a machine-checked proof of every quantum hybrid or an external audit.
The old H7 premise does not imply H7′, and no independent bound for H7′
is established. This is a proof-scope correction, not an engine failure.

A newer QROM theorem now has a scoped bridge from the complete two-phase
ideal R1 game to its FO game with R1's auxiliary public roles. The
rejection and prechallenge losses remain explicit, and the local sealed
checks and an internal counter-review pass in their stated scope.
Extending the theorem to those auxiliary quantum oracles and
building a deterministic RC1 resource card remain open. This route does
not replace the conditional bound above.
A separate review of two recent lattice-hardness results found no
applicable numeric bound for the exact R1 distribution at the enlarged
resource budget.

A strict theorem now bounds the PKE correction game for every
terminating message choice made after seeing an honest key by
`2^-300+aKG+aN12+aN13`. A second strict proof constructs the symbolic
worst-message selector and bounds its game. A third strict proof identifies
that game's probability with the QROM theorem's expected maximum over
honest keys, messages and fresh encryption randomness. These results
still depend on three unbounded primitive-game gaps. The separate
`2^-128` stress test for a tighter FO inequality remains a diagnostic;
the new conditional composition addresses the distinct RC1 `2^-32`
target. The fixed SHA3/SHAKE and native PKE assumptions
remain open. **Concrete C01 is open; R1 is experimental.**

An independent source audit has isolated the two remaining
construction-specific fixed-function proof steps: preserving the joint
key, coins and ciphertext in the passive game, and simulating adaptive
decapsulation with complete costs. Neither is yet bounded for R1.

The checked source IND-CCA certificate now includes the fully proved
ideal correction value `2^-300` alongside three explicit, unbounded
primitive advantages. Other FO and native terms remain open, so this
does not establish a concrete security level for R1.

The ideal correction proof now reaches the complete `BadAlone` event:
strict EasyCrypt establishes `Pr[BadAlone] <= 2^-300` under independent
ideal draws, with no numerical premise left in that ideal calculation.
The seeded fixed-function transfer and remaining IND-CCA terms are open.

The three seeded-noise games are now composed into the source IND-CCA
theorem with their distinct advantages and without double-counting the
seed alias. This is a checked conditional result; **concrete C01 is open**.

A strict, audited EasyCrypt proof now establishes a `2^-300` tail bound
for the abstract independent 256-coefficient correction law, including
the required rational arithmetic inside the proof system. The older
external exact-fraction check is tighter; the fixed-function and native
security gaps remain open.

A separate strict three-game hybrid now isolates the seeded-noise gap
into three explicit primitive advantages. It preserves the exact KG seed
derivation and handles seed aliasing within the relevant game. No
resource-qualified bound for these advantages has yet been established.

The latest strict FO certificates now insert the ideal 25-block
correction bound into the source IND-CCA inequality, including the
version with eight separate PKE differences. Their import audit and
independent replay pass. Primitive advantages, resource costs and the
transfer to fixed SHA3/SHAKE remain explicit hypotheses; **concrete
C01 remains open and R1 remains experimental**.

The [FO replay package](research/reproducibility/c01_fo/README.md)
now checks a source-game theorem for the genuine prechallenge and adaptive
decapsulation interface under a total ideal `G`. For every integer
`q >= 0`, the difference in success probability between the genuine
two-stage game and the mathematical postchallenge CCA game using
`R1OracleKEM` is at most the honest
mathematical decryption-failure probability, `q/2^256`, and the chance
that the prechallenge Decaps log exceeds `q`. The proof states its
adversary termination premises explicitly; source files and separate
import audits are included for replay.

This is a bound for one ideal-oracle game hop. Audited proofs now cover
several ideal sampler laws, the per-coefficient R1 noise calculation, and
the finite moments used by an ideal whole-game correction bound. A
numerical failure bound for seeded R1,
resource-indexed PKE and rejection assumptions, fixed SHA3/SHAKE
functions, and the Rust-engine security claim remain open. **Concrete
C01 remains open; R1 is experimental.**

A separately checked equality now couples the CCA games of the two FO
clones while retaining `R1OracleKEM` and each clone's own ideal oracle.
Under explicit public-key-hash and rejection identities, the source-hop
bound reaches the exact `FO_K` challenger of the codec clone. Applying
its full FO security theorem still requires the correct H-query budget,
termination contracts and resource-indexed cryptographic advantages.
A separately checked codec-clone wrapper rule now converts certified
prephase and postphase H-query caps into the exact FO query contract when
their sum fits the declared cap. The phase contracts remain premises;
this rule assigns no cap to an arbitrary adversary.
Its termination rule has also been checked against the exact two-oracle
type used by the FO theorem.
Universal lift lemmas now derive both FO wrapper premises from matching
prephase and postphase contracts for the same adversary. Those phase
contracts still require evidence for any chosen adversary class.

A newly imported EasyCrypt theorem now composes this source hop with the
full classical FO theorem for the codec clone. It preserves all eight FO
contributions separately and adds honest correction, prechallenge hit
and Decaps-log overflow. Its query and termination contracts, hash and
rejection identities, and induced CPA/correction/PRF advantages remain
explicit. It supplies **no numeric IND-CCA claim for fixed R1**.

A separate ideal seeded-correction model now defines the R1 noise
conversion from 192 uniform bytes per polynomial and proves that its
failure probability exceeds the independent-noise experiment by at most
`2^-256`. The link to the deterministic samplers in `R1HonestCorr`, the
rational correction certificate and fixed SHAKE remains open.

A newly checked deterministic EasyCrypt identity expresses mathematical
R1 PKE decryption, after exact vector serialization and ciphertext
compression, as the encoded message plus ring noise and the exact
compression residual. The [public FO replay](research/reproducibility/c01_fo/README.md)
includes its source and import audit. This identity does not yet bound
failure probability or justify the fixed SHA3/SHAKE implementation.
The same replay also proves that mathematical message recovery succeeds
when every centered error coefficient lies within `[-1919,1919]`.
New import-checked lemmas bound the compression residual, express the
noise of every serialized key pair independently of the message, and
prove that a mathematical decryption failure implies an out-of-range
noise coefficient. For honestly generated keys, the noise has the exact
R1 role and nonce schedule. An ideal-noise coupling now permits an
arbitrary, potentially correlated KeyGen seed pair while retaining a
`2^-256` seed-collision term. These are deterministic or explicitly
ideal-game results; the probability for fixed SHAKE and the complete
concrete C01 bound remain open.
The [source-pinned Rust noise check](research/reproducibility/c01_rust_noise/README.md)
also verifies the CBD(3) conversion for every possible 192-byte input
and the 25 role/nonce addresses. It does not assign a distribution to
SHAKE output or prove binary equivalence.
An audited signed-convolution theorem also connects the ideal CBD(3)
byte blocks to the ring-noise expression modulo 7681, coefficient by
coefficient; the rational-certificate reader pins these proof sources.
The full five-draw ideal noise game is now proven to have the same bad-event
probability as the 25 independent CBD byte blocks. A separate exact
marginal theorem connects the honest FO correction game to this noise
event under ideal `G`.
Another audited theorem bounds the four exact FO correctness contributions
by `393226 * Pr[BadAlone.bad_noise]`, under the displayed termination
premises of the correction adversaries. This removes message selection
from those terms; it does not yet bound the fixed-function probability.
The newest audited full-source composition uses the proven honest marginal
and a signed-tail premise to give a correction term of
`393227 * (tail_bound + 2^-256 + eps_N)`. It retains the two CPA terms,
rejection, query costs and Decaps overflow. `tail_bound` and the
25-output distinction bound `eps_N` are explicit assumptions; the latter
uses mathematical sampler interfaces and is not a bound for fixed SHAKE.
Separate strict EasyCrypt capsules also prove the exact 256-coefficient
union bound for the signed ideal-noise event and connect the 25 scheduled
ideal-`N` calls to a total ideal-function table. The per-coefficient MGF
and the table's joint projection to `Ideal25` are still open.
A further audited corollary substitutes the coefficient-tail premise
directly into the full classical FO source inequality; its value is
still unproved for the executed SHAKE functions.

The public [matrix-game replay](research/reproducibility/c01_matrix_game/README.md)
checks a conditional one-key coupling between the source matrix sampler
and its bounded mathematical model, including adaptive Decaps responses.
Its 1,000 archived seeds are a finite control, not a population bound for
fixed SHA3/SHAKE. The [FO replay](research/reproducibility/c01_fo/README.md)
now checks the separate KeyGen, Encaps and Decaps operation equivalences
and their lift to the full mathematical `CCA.main` game under a shared
oracle and explicit hash/rejection identities. This remains a conditional
ROM result; the executed fixed-function engine and a numerical R1
IND-CCA bound are not established. **Concrete C01 remains open; R1 is
experimental.**
The Rust engine, parameters and formats are unchanged.

A separate [source-pinned scalar NTT replay](research/reproducibility/c01_rust_ntt/README.md)
checks the modular arithmetic and the full forward and inverse basis
matrices of a transcription of the Rust loops. Its algebraic argument
extends the result to all canonical polynomial inputs in that model.
The transcription remains a trust boundary; it is not a proof of the
compiled binary or of KEM security.

The [PKE codec replay](research/reproducibility/c01_rust_codec/README.md)
checks the scalar quantizers and bit layouts across their full stated
domains. A separate conditional composition relates the transcribed
PKE and KEM control flow to the mathematical models. The complete
Rust-to-model equivalence remains unproved.

## Project checkpoint — 10 December 2026

A [machine-checked FO security proof](https://eprint.iacr.org/2024/843)
provides a **conditional classical** route for R1. The public, source-pinned
replay imports its generic theorem into R1-sized adapters and proves the
message-space cardinality premise. Further checked modules define the
rank-six quotient-ring PKE algebra, its 13/5/1-bit codecs and the exact
coefficient compression residual. They prove a bounded first-free message
prefix and a 32-step indexer for the proof's explicit enumeration. A separate
trace model bounds the difference between two abstract CCA games that give
an ordinary or a blocked Decaps response for the future challenge ciphertext
during the prechallenge phase, retaining a symbolic correction term.
The correspondence of that model to the source FO game, the seeded sampler,
fixed SHA3/SHAKE operations and the executed Rust program remains unproved.
Full reduction resources and native hardness advantages also remain open.
**Concrete C01 remains open, and R1 is experimental.** The detailed findings are in the
[C01 research status](docs/ETAT_RECHERCHE_C01.md) and the
[conditional FO note](docs/ARGUMENT_FO_CONDITIONNEL_R1.md).

A separate public KEM control model now defines the three KEM operations
over the checked mathematical PKE and codecs. It proves conditional honest
key agreement and two limited encoding properties. A source-pinned reader
and a separately transcribed check examine the Rust canonicality validator;
the new Windows CI job repeats these checks with a pinned solver. This is a
functional model and a restricted source check. It does not establish a
Rust-to-model equivalence, a fixed-function bound or C01 closure.

A sampler extension specifies the CBD(3) byte conversion and a bounded
matrix rejection stream, then defines the noise conversion in a separate
PKE/FO clone. Its exact ideal-stream calculations are replayable. The
fixed SHAKE outputs and their law, the uncapped sampler's full behavior,
and the program link remain open.

A follow-up audit now bounds the source-visible PKE calls in the generic
FO reductions and gives an efficient realization of one formal fallback.
Separate checks confirm the numerical thresholds required of the fixed
primitive assumptions and the scope of a recent sponge theorem. These
checks do not supply those assumptions, a complete physical reduction
budget, or a proof for fixed SHA3/SHAKE. The research status and test record
state the exact limits.

A further bounded mathematical comparison clarifies the sampler's
termination condition without changing the shipped engine. A separate
review of the exact seeded-matrix games keeps their unknown advantages
distinct from historical attack-cost estimates. An adversarial internal
reading found no material error in the declared conditional classical
argument. None of these results supplies a concrete C01 security level.

The `M` numbers identify **work packages, not releases or engine versions**.
They have not gone back to M15:

| Track | Last numbered work | Meaning today |
|---|---|---|
| Delivered Rust engine | M10 | Working R1 KeyGen, Encaps, Decaps and rejection; experimental, not production-qualified |
| Public reproducibility | M15 numbered; FO unnumbered | Historical arithmetic/NTT replay pinned to its original source commit, plus a separate current EasyCrypt FO replay job |
| Engine qualification | M23 | Latest numbered, scoped PC/AArch64 qualification work; detailed later records are local |
| C01 security research | M28 | Latest numbered, scoped C01 work; subsequent Blocks 1–4 and the 20–21 November studies are unnumbered |

An earlier unnumbered C01 follow-up bounds source operations for the
classical reduction under explicit ideal-game caps, checks candidate proof
routes for the fixed functions, and examines both native Module-LWE games.
The local readers, seals and internal counter-reading pass. Complete
physical resource bounds, native advantage bounds and fixed-function
transfer are still missing; one evaluated method is not a security level. **Concrete
C01 remains open; R1 is experimental.** The engine is unchanged.

A further exact-parameter theorem review and fixed SHA3/SHAKE review have
now been checked and counter-read. The examined publications do not supply
the required finite decision-advantage bounds or a bound for the executed
fixed-function KEM. These are limits of the examined proof routes, not
evidence of an R1 break. **Concrete C01 remains open.**

Further checked conditional work connects those source counts to the
classical ideal-game reduction, examines a shared random-permutation model,
accounts for the sampler stop event in that model, and isolates a passive
seeded-PKE statement for fixed functions. The ideal model's stopped KEM
call cap is also checked under its declared interface and budgets. Their
premises remain unproved and their games do not combine into an IND-CCA
claim for the executed R1. The [research status](docs/ETAT_RECHERCHE_C01.md)
tracks the precise boundaries.

A local executable reference for the public decapsulation simulator has
also been checked against frozen historical Rust vectors and an independent
Python oracle. Its measured time and memory are machine observations,
not bounds on the full reduction. A separate three-case check ties the
adapter to a fresh build of the current Rust source; it is not a full
binary qualification.

A newly published quantum-lattice result is now included in the literature
screen. Two theorem applicability checks found no direct numerical
instantiation for the exact R1 games. This is not a bound on R1's quantum
resistance. A separately pinned
modern native-attack estimator failed its predeclared witness calibration,
so no R1 cost or security level was imported from it.
The remaining theorem statements in that paper were also screened in a
separate local study. A counter-reading corrected an omitted condition in
its initial version; both versions are retained. The corrected scope gives
no complete R1 attack cost or IND-CCA bound.

A separate fixed-function proof study rules out one narrowly specified
public-view Decaps simulation as a route to a small adaptive error under
its own passive-security premise. It leaves richer simulations and direct
proofs open and does not identify a defect in the engine. **Concrete C01
remains open.**

Further independent checks found no material arithmetic gap in the scoped
classical ideal-game composition. Separate studies of richer Decaps
simulation and direct fixed-function game hops remained conditional on
unestablished, resource-indexed premises. Their original records and
cost-accounting errata are retained locally. They do not change R1 or
close concrete C01.

An unnumbered **exact-R1 C01 audit** now joins the existing conditional
argument, a quantified resistance gate and the six fixed primitive roles
under one source scope. Its three local dossiers have passing readers and
seals. No independent native advantage bound or applicable fixed-function
transfer was obtained; the newer theorem examined is not a direct proof
for R1. **Concrete C01 therefore remains open.**

[Kaiburr](https://eprint.iacr.org/2026/2730) is relevant public prior work:
its authors study the 6 × 256 dimension and publish
[implementations](https://github.com/cryptojedi/kaiburr) for larger ranks.
Its parameters and construction differ from R1, so its
correctness and resistance results do not transfer here. This project
makes no claim of exclusive use of extended ML-KEM dimensions.

A separate December study evaluates a single-ciphertext R2 architecture
after the parameter screen. Its mathematical correction was recomputed.
**Erratum, 10 December:** a recheck of the source theorem found a
transcription error in the initial quantitative proof-term screen. Its
original threshold verdicts are withdrawn. The corrected local replay and
a separate recalculation agree: none of the seven initially displayed
splits passes the first illustrative theorem-term threshold. This result
concerns the bound, not a measured weakness of the KEM.
The larger public view still lacks a resource-matched resistance bound,
and the fixed-function instantiation is unqualified. **No R2 construction
is selected or implemented; concrete C01 for R1 remains open.**

A separate, precommitted native-resistance study replayed the exact
rank-six, degree-256 structure and seven earlier parameter tuples. Its
calculated diagnostics passed independent checks, but the reviewed tools
do not yet yield an applicable native Module-LWE attack cost and advantage
for those exact distributions. The new architecture has a different
public view and needs its own evaluation. These results assign no security
level and do not change the R2 or C01 decisions.

The preceding work is a pre-registered R2 parameter comparison across eight
profiles, including ML-KEM-1024 and R1 as separate witnesses. Its correction
screen was independently checked within an ideal independent-noise model.
The first resistance screen completed all 28 planned jobs and passed local
verification, but the initial classical cost model is outside its documented
fit for every rank-six profile. The frozen decision selects **no R2**;
three candidate profiles remain incomplete and two are disfavored only in
a paired sensitivity model. A separate, precommitted classical sensitivity
study completed all 14 planned jobs and returned the same directional
screen; its model is asymptotic and has no complete memory bound. Its costs
are kept separate from the first lot. The November R2 architecture study
also proves universal
decoding correctness for a revised mathematical rank-six PKE, but gives no
complete security bound. The concrete R1 security argument **C01 remains
open**. Later M numbers do not
certify security or change the experimental status of R1. The two engine CI
jobs check current `main`; the separate M15 job replays its historical
snapshot. See the [C01 scope](docs/ETAT_RECHERCHE_C01.md) and
[verification record](docs/TESTS_AND_EVIDENCE.md).

## Current research status — C01 construction gates, 10 December 2026

The new architecture screen studies a distinct mathematical PKE with one
ciphertext and shared internal work across message blocks. An exact
correction calculation and a conditional passive-security reduction were
recorded with a separate internal review. The initial quantitative use
of a published theorem has been withdrawn under the erratum above and is
replaced by the corrected local replay. This is a candidate for further
analysis, not a finished R2 KEM or a proof for fixed SHA3/SHAKE. See the
[research report](docs/RAPPORT_RECHERCHE.md).

The December [R2 selection protocol](docs/PROTOCOLE_SELECTION_R2.md) fixes
the profiles, model pairing, correction target and verdict vocabulary before
new resistance acquisition. The correction capsule and an independent
decoder review agree within the stated ideal model. The first estimator lot
completed 28/28 jobs; its fit limit prevents a firm classical ranking of
the rank-six candidates. A candidate that passes the scoped screen is
**not** an R2 KEM choice: an applicable construction-specific IND-CCA
argument remains a separate gate.
R1 code, formats and API are unchanged, and concrete C01 stays open.

A revised mathematical rank-six, degree-256 base PKE now has a universal
correction certificate for `q=13313`, independent `CBD(1)` noise and
uncompressed ciphertexts: every coefficient error is at most `3073`,
below the decoder margin. The proposed Naor–Yung route and 32-byte KEM
conversion are conditional on an independently bounded IND-CPA base PKE
and a suitable noninteractive proof for the exact joint-encryption
relation. No such proof system, concrete security bound, or R2 engine is
selected. With explicit uniform matrices, two public keys total at least
37,632 bytes before the CRS and two ciphertexts at least 6,272 bytes
before the proof. This two-ciphertext design has a material cost relative
to the single-encapsulation objective. A paired historical Core-SVP
screen gives lower modeled costs for this candidate than for R1 in all
six variants; it supplies no overall security rating or native attack
assessment. The scoped result and its sources
are in the [research report](docs/RAPPORT_RECHERCHE.md); detailed readers
remain local. R1 code and its concrete C01 status are unchanged.

Two new classical routes analyze the R1 challenge worlds together with
adaptive Decaps. A signed world-to-world identity can cancel matching
simulation errors; a filtered-PKE game can simulate the exact Decaps
responses. Both pass scoped finite logic checks, but neither has an
independently justified, resource-matched security bound for fixed R1.
This is a decision about these proof routes, not evidence of an R1 break.
The R2 architecture gate has screened the previous candidates and a
further direct matrix-LWE KEM. No candidate yet has a reviewed theorem,
concrete parameters and costs for the requested rank-six, degree-256
module profile with a 32-byte key. **No R2 architecture is selected and
no R2 code was written.** This is a bounded screen, not a claim that no
suitable construction can exist.
The detailed capsules remain local and excluded from GitHub. No R1 engine
code, parameters, formats or API changed. **Concrete C01 remains open;
R1 is experimental.** See the [research report](docs/RAPPORT_RECHERCHE.md)
and [chronological journal](docs/JOURNAL_RECHERCHE.md).

The preceding nine-term audit found the following:

The nine terms of the classical fixed-function R1 argument have now been
examined together. Five have exact universal ceilings of `1−2^-256`;
the other four have only trivial ceilings at practical induced resources.
These figures yield no CCA security bound. A conditional constraint shows
that the selected public-view Decaps simulation cannot make all nine
terms small under matched passive-secrecy, honest-correction and adaptive-
correction premises.
This limits that **proof route**, not the engine's measured functionality or
R1's unknown resistance. We have held this additive route and recorded the
next decision in the [research report](docs/RAPPORT_RECHERCHE.md). Three
local evidence capsules are outside GitHub; no code or parameter changed.
**Concrete C01 remains open; R1 is experimental.**

The preceding source-level R1 work composes the exact classical challenge,
Decaps and correction games into a **conditional nine-term inequality**.
The terms have no adopted **security-useful** numerical bounds at the
induced resources; the universal ceilings above do not change that.
For a well-correcting profile, the selected statistical challenge route
cannot provide a small security gap; a computational property of the
fixed G/PKE coupling is needed. A Decaps simulator limited to public
information encounters an obstacle before and after the challenge.
Answering prechallenge queries through a real oracle moves the remaining
proof to a stronger CCA1 game. A separate adaptive-correction game makes
the needed premise explicit, but its illustrative quantitative allocation
is not established by the earlier mean-error certificate. Those four
local capsules are outside GitHub and cannot be replayed from this public
repository alone. No engine code, parameters, formats or API changed.
**Concrete C01 remains open; R1 is experimental.**

The preceding local research gives a conditional reduction for the **full
classical IND-CCA game with six independent typed random oracles**. It
accounts for adaptive decapsulation and links the remaining challenge
problem to two decision Module-LWE distributions at the exact R1
dimensions. Their hardness at the reduction's enlarged resource budget
has not been proved. A replayable fixed SHA3/SHAKE game harness and
independent role checks validate bounded execution paths, but they do
not transfer that ideal-model proof to the implemented fixed functions.
The 20 November **unnumbered five-block follow-up** separates the remaining
fixed-function obligations. It gives a scoped passive challenge-key game
decomposition, rules out the selected public-view Decaps extraction route
as a small-error certificate under its stated premises, and rules out a
global statistical transfer of the ideal correction certificate. It also
recalculates the numerical premises of the classical ideal-game bound.
The fifth block integrates these results and keeps the concrete closure
gate open. These are decisions about specific proof routes, not findings
of a break or a new security level; the local acquisition capsules are not
replayable from the public repository alone.
An exact source-level fixed-function lemma now controls prechallenge
coincidences and excludes accepted postchallenge recovery of the challenge
message through a different ciphertext. A conditional CCA-to-CPA
decomposition names the remaining challenge-key, adaptive extraction and
adaptive correctness terms; none has a security-useful numerical
fixed-function bound.
**Concrete C01 remains open; R1 is experimental and is not qualified for
production.** The detailed new proof and acquisition capsules remain
local and outside Git. See the [research report](docs/RAPPORT_RECHERCHE.md),
[C01 scope](docs/ETAT_RECHERCHE_C01.md) and
[verification record](docs/TESTS_AND_EVIDENCE.md).

The CI engine jobs test the current `main` source. The separate M15 replay
job checks out its frozen publication commit, whose source bytes are pinned
by the M15 manifest; it verifies that historical evidence independently.
The [most recently verified run before this checkpoint](https://github.com/MajidNIMAR/mlkem-1536-core/actions/runs/44728299795)
passed on Windows, Ubuntu and the frozen M15 replay. The
[workflow page](https://github.com/MajidNIMAR/mlkem-1536-core/actions/workflows/ci.yml)
shows the status of subsequent commits.

### Earlier 19 November classical shared-permutation work

**Classical shared-permutation follow-up:** the ideal challenge-key hop
can be related to a common random permutation only after accounting for
oracle work performed by its simulator; the remaining target-query event
has no adopted bound. A separate, restricted game without direct
permutation access transfers the adaptive correction estimate under a
deterministic total budget of `2^32` permutation calls: its bound is below
`2^-192` for monitored honest-key encryptions. This is an ideal-permutation
result, not a claim for fixed Keccak-f, quantum queries or the full
IND-CCA game. **Concrete C01 remains open.** Detailed records stay local.

**Earlier local C01 work:** a selected generic extraction route was checked
against R1's exact message and key sizes and does not supply the missing
challenge-key proof. A narrow ideal-oracle challenge-key hop isolates a
still-unbounded target-query event and an explicit pre-challenge Decaps
term. An internally reviewed lemma bounds honest decapsulation errors for
one key and every message in the same typed ideal-oracle game. It also
removes one conditional decoding-error term from the adaptive trace
argument. These results do not construct the required witness extractor,
bound the target-query event, or transfer to fixed SHA3/SHAKE. One new
Rust regression test checks a source-level noise-coincidence identity; the
production engine, parameters and wire formats are unchanged. Detailed
proof and review capsules remain local, outside Git. **Concrete C01 is open;
R1 is experimental.** See the [current C01 scope](docs/ETAT_RECHERCHE_C01.md)
and [verification record](docs/TESTS_AND_EVIDENCE.md).

An additional classical ideal-oracle calculation covers adaptively chosen
evaluations under a budget of at most `2^32` distinct noise seeds, including
direct oracle calls and any simulator work. Its exact rational upper bound
on the stated correction event is below `2^-195`. This is a scoped
correctness result, not an IND-CCA security level or a claim about the fixed
primitives.

**An earlier local proof-route cycle** checked a public-key distribution
switch, a conditional adaptive-decapsulation coupling and a quantitative
classical ideal-permutation bound for the six SHA3/SHAKE roles. Independent
finite readers and scope checks passed. These results do not supply an
efficient challenge-key or Decaps reduction for the exact fixed-function
R1 KEM; the quantum and fixed-function transfers remain open. The engine
and wire formats did not change. **Concrete C01 remains open and R1 remains
experimental.** The detailed capsules are retained locally, outside Git.

**A further closure attempt has verified new scoped lemmas, a decoding
certificate and an honest-correction game bridge for the exact R1 profile.**
The bridge still contains fixed-function terms without adopted numerical
bounds; the challenge-key and adaptive-decapsulation reductions are unresolved. A generic search
result is an upper cost bound, not proof of resistance. The Rust workspace
was rechecked locally (strict Clippy, 46 tests with all features). Detailed
research capsules remain local. **R1 is experimental and concrete C01 is
open.** See the [current C01 scope](docs/ETAT_RECHERCHE_C01.md),
[research report](docs/RAPPORT_RECHERCHE.md) and
[verification record](docs/TESTS_AND_EVIDENCE.md).

**Blocks 2–4 have scoped local results.** R1's actual sizes, correction
model and selected resistance estimates have been recomputed, but the
security parameter freeze is held because no fixed-function IND-CCA bound
has been established. A source and size review of selected R2 routes did
not identify a viable rank-six-by-256 construction with verified proof,
parameters, formats and cost. The current R1 engine passed fresh local
Rust checks, 64 comparisons to the independent Python reference and 256
exchanges with 256 rejection checks; a preparatory external review packet
has been drafted, but no external review has been received. These detailed records remain
local, outside the public repository. **R1 remains experimental and C01
remains open.** See the [research report](docs/RAPPORT_RECHERCHE.md),
[C01 status](docs/ETAT_RECHERCHE_C01.md) and
[verification record](docs/TESTS_AND_EVIDENCE.md).

### Earlier Block 1 proof-route decision

The post-M28 **Block 1** examined whether the missing fixed-function
challenge-key and adaptive-decapsulation arguments can be supplied by the
selected proof routes for unchanged R1. New formal counterexamples and a
bounded simulation result reject those routes as complete justifications;
an independent internal reading checked their stated scope. A review of
selected primary literature found no theorem that supplies the missing
transitions for the executed construction. This is a decision about the
**proof routes examined**, not a cryptanalytic break or a general
impossibility theorem. The detailed capsule is retained locally, outside
the public repository.

**Concrete C01 remains open.** There is no fixed-function IND-CCA bound,
new security rating, engine change, hosted CI run or external audit from
this block. The next research decision is whether to develop a
construction-specific R1 argument or a separately specified construction.
See the [research status](docs/ETAT_RECHERCHE_C01.md) and
[verification record](docs/TESTS_AND_EVIDENCE.md).

## Earlier research — M24–M28 C01 work, 19 November 2026

Five further **local research blocks** examine the complete security argument
for the unchanged R1 KEM. M24 fixes the exact public-function challenge game
and rules out circular proof shortcuts. M25 checks seeded-PKE distribution and
recomputes a bounded, common-model cost panel; those estimates are not bounds
for the real seeded KEM. M26 establishes one conditional game hop for the
rejection function and links all six primitive roles to the source. M27
composes the selected results and identifies the independent challenge-key
argument and adaptive-decapsulation reduction still needed. M28 retains R1 as
experimental and records a separate, unimplemented construction candidate for
further study. The scoped M24–M28 records and internal reviews are retained
locally, outside this public repository.

**Concrete C01 remains open.** These blocks do not prove fixed-function
IND-CCA security for R1, assign it a security level, qualify a quantum-secure
R2, or change the engine's parameters, source, formats or API. No new hosted
CI run, external cryptographic audit, public replay package or production
qualification is credited. See the [research status](docs/ETAT_RECHERCHE_C01.md)
and [test record](docs/TESTS_AND_EVIDENCE.md) for scope and provenance.

## Earlier research — M20–M23 scoped engine qualification, 19 November 2026

**M20–M23 are four locally retained and internally reviewed cycles on the
unchanged experimental R1 engine.** They add bounded build, coverage, image
and portability evidence. M10 remains the delivered engine reference.

M20 produced byte-identical Windows GNU CLI and benchmark images from two
independently extracted source locations on the same PC. Both CLI images
passed 16 fresh exchanges and 16 rejection checks. This establishes source
path invariance for the declared build chain, not reproducibility between
machines.

M21 ran 176 synthetic inputs from four API families in **one** Linux LLVM-
instrumented image. The retained profile and export show 18 exercised outcomes
among 24 mapped branch outcomes in the active R1 source files. These counts
are specific to this image, toolchain and corpus; they are not an inventory of
all program paths or a measurement of the release executable. Historical P0
code is counted separately.

M22 linked bounded binary witnesses and functional diagnostics to the exact
retained Windows PE and Linux x86-64 ELF images. Both images reported the same
R1 profile and each passed 16 fresh exchanges and 16 rejection checks. This
does not establish whole-program source-to-binary equivalence.

M23 built and examined a Linux AArch64 release ELF with the pinned cross-build
chain. Under QEMU user emulation, that image reported the same R1 profile as
the PC witness and passed 16 fresh exchanges and 16 rejection checks. This
qualifies the stated emulated Linux execution, not Android or a real device.

The source, parameters, wire formats and API of R1 did not change in these
cycles. **R1 remains experimental and concrete C01 remains open.** None of
these results proves general constant time, erasure or cryptographic security.
The detailed M20–M23 evidence is retained locally, not included in this
repository. There is no new hosted CI result, public replay package, external
audit, NIST certification or production qualification.

## Earlier research — M19 scoped build and coverage qualification, 19 November 2026

**M19 was a numbered engine qualification cycle; its result was
`M19_COMPLETE_SCOPED`.** M10 remains the
delivered engine reference. The C01 and
block-3 studies address a separate cryptographic security obligation.

**The Rust R1 engine is executable and remains experimental. Its complete
concrete security qualification (C01) is open.** The engine sources, parameters,
wire formats and archived canonical binary have not changed in the recent research
cycles. There is no NIST certification, external cryptographic audit, global
security rating or production qualification.

M19 resolved two specific M18 measurement gaps on the declared PC targets.
A one-line Windows GNU linker configuration change gave **raw, byte-identical
CLI and benchmark executables from two new clean builds** on the same host.
Both CLI images kept the R1 profile and passed 16 fresh exchanges and 16
rejection checks; a benchmark image emitted 30,000 structurally valid
observations as an execution check. Rust workspace tests, formatting and
strict Clippy passed after the configuration change. Separately, four Linux
LLVM-instrumented harnesses produced authentic, nonzero branch counters
linked to their retained images and corpus. This is partial branch coverage
of the instrumented source, not a measure of the release executables or an
exhaustive path inventory. Internal cross-review checked both results.

M19 changed no cryptographic core code, parameters, formats or API. Its
same-host reproducibility and instrumented coverage results do not establish
cross-host reproducibility, constant time, erasure or concrete security.
There is no new hosted CI run or public replay package for M19. Concrete C01
remains open.

**M18, the preceding PC qualification cycle, remained partial.** Its
negative Windows reproducibility and missing branch measurement were the
starting points for M19.

M18 fixed the source and two PC targets before acquisition. A new Windows API
check passed **16 Rust/Python reference comparisons** and 32 regression
decisions. Both selected Windows and Ubuntu executables passed aggregate
diagnostics of **16 fresh exchanges and 16 rejection checks**. Formatting,
strict Clippy and Rust workspace tests passed on both systems. Four fresh
ASan campaigns met their predeclared CPU budget. Each OS also produced 30,000
benchmark observations in paired series against an ML-KEM-1024 implementation. In these
local measurements R1 is approximately **five to six times slower** across
the three measured operations; the figures do not compare security levels.

Two clean Ubuntu builds were byte-identical. The two Windows builds differed
in PE header metadata, so raw binary reproducibility on Windows **failed**
the stated criterion. LLVM line coverage was measured per harness; branch
coverage was **not acquired**. A finite PC timing diagnostic found no signal
at its predeclared triage threshold, which is not proof of constant time.
No new core defect was established in the selected checks, so M18 made no
cryptographic code or format change. The full binary, memory and concrete C01
obligations remain open. M18 has an internal cross-review and retained local
evidence; it is not an external audit or a new public replay package.

The preceding research work packages remain described below and in the
[C01 scope note](docs/ETAT_RECHERCHE_C01.md). Their earlier test counts are
not added to M18 as new acquisitions.

The [verification and test record](docs/TESTS_AND_EVIDENCE.md) separates public
CI and the public M15 replay lot from local research checks. Counts from
different cycles are not summed into a security score. Detailed recent
instruments, acquisitions and internal reviews remain unpublished.

## Earlier research — executable studies and ideal-model interfaces

**R1 remains experimental. Its complete concrete security qualification,
tracked as C01, remains open.**

The latest private research cycle adds an executable resistance-study pipeline,
independent replay of the retained acquisitions, and explicit resource
accounting. Reduced-model calibration and native-parameter observations keep
their separate scopes; recorded budget limits are retained and do not become
claims of general hardness.

The mathematical work also develops a bounded coherent ideal-interface
transport and a resource-parametric treatment of fully charged pre-key
processing. These internally reviewed results have explicit model and resource
conditions. They do not establish a security transfer to fixed SHA3/SHAKE
functions or extend earlier numerical budgets without accounting for the cost.

Selected local component verification passed **66 distinct targeted tests in
five suites**. These are private research checks, not a new public CI suite or
a newly published replay package. Detailed instruments, experimental records
and reviews remain private. M10 remains the delivered engine; its sources,
parameters, formats and canonical binary are preserved.

Read the [updated scope note](docs/ETAT_RECHERCHE_C01.md) for the relationship
to the earlier conditional argument and the public M15 replay lot.

## Earlier research — M17 and the conditional C01 argument, 18 November 2026

The following describes the November assessment. The 20 December audit
above supersedes its completeness judgment for the QROM/RC1 composition.

**R1 remains experimental. Its conditional IND-CCA argument has been
consolidated and internally reviewed in the declared QROM/RC1 model.
The complete concrete security qualification of R1, tracked as C01 in that
stronger sense, remains open.**

The [current scope note](docs/ETAT_RECHERCHE_C01.md) records the renewed
proof-scope review alongside the remaining confidence and instantiation work.
The argument covers a single honestly generated key, classical adaptive
decapsulation requests and the stated quantum oracle interface. It uses an
explicit resource-indexed MLWE assumption. Its numerical truth and the
transfer to fixed SHA3/SHAKE functions are not established by the conditional
theorem. The note records the oracle and preprocessing boundaries.

M17 extends the scoped resistance, population, resource, program and PC-image
studies. The targeted C01 work then consolidates the reduction, correctness,
implicit rejection and resource accounting into one conditional argument.
The two native MLWE premises can be covered by one hypothesis with an
explicitly enlarged resource budget. The retained working checkpoint is
satisfied under that hypothesis; it is not a global security-bit rating.

Selected local validation passed **18 jobs and 217 targeted tests for M17**,
and **nine jobs and 42 targeted tests for the C01 work**, with no skipped
tests in either selection. These are distinct internal research validations,
not new public CI suites. Detailed instruments, acquisitions and reviews
remain private. At that historical checkpoint, the public reproducible
research lot was the M15 arithmetic/NTT subset described below; the later
unnumbered FO replay is linked near the top of this README.

M10 remains the delivered Rust engine. These studies preserve its sources,
parameters, wire formats and canonical binary. The final profile freeze is
deferred; no global superiority over ML-KEM-1024, NIST certification, external
audit or production suitability is claimed. Earlier milestone sections below
retain the scope of their recorded results.

## Earlier research milestone — M16, 18 November 2026

**R1 remains experimental. C01, the complete concrete R1 security argument,
remains open, and the final cryptographic profile freeze is deferred.**
M10 remains the delivered Rust engine; M16 leaves its sources, parameters,
wire formats and canonical binary unchanged.

The [M16 scope note](docs/ETAT_RECHERCHE_M16.md) summarizes five internally
reviewed workstreams:

| Workstream | Scoped progress |
|---|---|
| PKE resistance | Exact calibration of a restricted decision family for R1 and the reference profile; no full-adversary MLWE bound |
| Seeds, fixed primitives and correctness | Constructive resource maps and explicit population conditions; statistical assurance remains separate from cryptographic advantage |
| Program conformity | Additional source-linked encoding, sampling and conditional PKE/FO contracts, with distinct control implementations |
| PC images | 40 direct-frame wipe-path obligations across four recorded Windows/Linux images, limited to the selected normal paths and modeled writes |
| Composition and candidate decision | Context and premise checks retain R1 for research while deferring its final freeze |

The selected M16 results passed **nine local validation jobs and 113 targeted
tests, with no skipped tests**, plus internal cross-reviews. This is a
published summary of local research. The detailed M16 instruments, acquisitions
and review records remain private; the 113 tests are not a new public CI suite.
These results do not establish whole-KEM/compiler verification, universal
erasure, constant time, an external audit or production suitability.

The separate public M15 arithmetic/NTT replay lot and its commands remain
available below.

## Delivered engine and historical public M15 replay evidence

**M10 remains the delivered Rust engine.** It implements KeyGen, Encaps,
Decaps and implicit rejection for the specified R1 construction. Subsequent
security work, through M28 and the unnumbered C01 studies, develops the
argument while retaining the R1 cryptographic operations, parameters and
formats. Later test-only source changes are checked by the current engine
CI jobs.

The first [public M15 replay lot](research/reproducibility/m15/implementation/README.md)
now supplies **31 source-linked arithmetic SMT obligations**, an algebraic
NTT certificate with **131,072 checked linear coefficients** and **21
component tests**. Its **18 packaging-tool tests** are a separate suite.
The remaining M11–M15 workstreams are described in the
[progress note](docs/ETAT_RECHERCHE_M15.md); their detailed acquisitions and
reviews remain private.

**C01, the complete concrete R1 security argument, remains open.** This
replay lot makes a bounded part of the research independently examinable;
it does not establish whole-KEM or compiler verification, constant time,
universal erasure, an external audit or production suitability.

### Replaying the public M15 lot

From a checkout containing the lot, on Windows x64 with CPython 3.13 x64:

```powershell
python -I -S -B research/reproducibility/m15/implementation/setup_windows.py
python -I -S -B research/reproducibility/m15/implementation/verify.py
python -I -S -B research/reproducibility/m15/implementation/test_tools.py
```

The installer downloads the pinned official Z3 wheel into a local cache;
the verifier does not download or install dependencies. The
[lot guide](research/reproducibility/m15/implementation/README.md) documents
the offline mode, integrity-only mode, receipts and trust dependencies.
No Rust compiler, engine binary or private research archive is needed for
these checks.

These commands have been exercised from an independent fresh local clone,
including a new solver download and a second offline replay. That is a
recorded same-host Windows/CPython check, not a new-machine experiment.
A dedicated Windows job in the [CI workflow](.github/workflows/ci.yml)
runs the lot and preserves its receipts and logs. Hosted success must be
checked on the workflow run for the revision being examined.

## Historical research progress — M11–M15

At this historical checkpoint, the research program had advanced through
M11–M15 while **M10 remained the delivered engine reference**. M15 added targeted cryptanalysis,
constructive accounting for fixed SHA3/SHAKE computations, conditional
per-key correctness certificates, matched comparisons with ML-KEM-1024 and
source-linked arithmetic verification.

M15 records **16 new analysis jobs, 28,484 cost evaluations and 32 matched
profile comparisons**. Its scoped verification includes **31 universal
arithmetic obligations checked with SMT** and an algebraic NTT certificate.
The final local integration passes **27 checks and 82 targeted tests**,
with cross-reviews by other internal reviewers. These counts describe
specific instruments and models, not a global security level.

A sufficient margin is available at the declared working checkpoint under
explicit ideal-model and quantitative assumptions. **The full concrete R1
security argument, C01, remains open.** The required hardness assumptions,
fixed-primitive transfers and final CCA comparison are not established by
these results. The scoped proofs do not formally verify the whole KEM or
its compiler, and the internal reviews are not an external audit.

The [public progress note](docs/ETAT_RECHERCHE_M15.md) explains these boundaries.
The arithmetic/NTT lot above publishes one delimited subset of these results.
The other research programs, raw artifacts and detailed reviews remain
private; this is not a replay bundle for all M11–M15 studies. The **82
internal research tests** are distinct from the 21 public component tests,
the 18 packaging-tool tests and the public engine CI suite.
The engine source, R1 parameters, wire formats and canonical binary are
unchanged by these studies.

## Delivered engine and public evidence — M10

**M10 is the delivered engine reference, qualified internally on the recorded
PC targets.** It preserves the R1 construction, wire formats and deterministic outputs. SHA3/SHAKE material
is written into existing secret owners; borrowed SHAKE finalization keeps
the absorbed state subject to wiping, and the local decapsulation output
owner remains alive until after copying. The [four-image PC review](docs/REVUE_CYCLE_SECRET_M10.md)
qualifies removal of two observed normal-return stack residues. The first
two M10 iterations and their negative evidence are retained. Sensitive mask,
ABI/register/dependency/caller copies and global constant time remain open.

The fresh M09 → M10 comparison contains **40,000 latencies and 432 memory
observations**, with all preregistered budgets passed. Median changes range
from **4.31% lower to 2.20% higher**, depending on operation and OS. Observed
decapsulation touched-stack maxima fall by **224 bytes on each OS**;
Windows encapsulation rises by **16 bytes**. Requested allocation counters
do not increase. A separate 32,000-observation timing diagnostic has no
threshold crossing; it does not prove constant time. See the [M10 study](docs/M10_MOTEUR_ET_QUALIFICATION.md)
for complete distributions, costs, source/image identities and limitations.

The [M10 security composition](docs/SECURITE_M10.md) supplies explicit matrix,
noise and classical FO reductions, with conditional quantum analyses and
resource maps. The [parameter decision](docs/DECISION_PARAMETRES_M10.md)
records **40 fresh finite-sample estimates and 20 strict pairs favourable
to the R1 proxy**. These are declared attack-cost models, including
extrapolations; they give no certified global bit rating or constrained-RAM
optimum. R1 is retained for development; **C01 and final cryptographic
parameter selection remain open**. External review is deferred.

The new four-harness ASan/std-rebuilt campaign has completed with no observed
defect: **8,041.14 total CPU seconds**, including **7,408.48 conservative
post-INIT CPU seconds**, with each harness exceeding its own 1,800-second
budget. It records **33,197,231 post-INIT executions including repetitions**
and 3,968 harvested entries deduplicated within each harness. Historical
runs, compilation and initialization receive no post-INIT budget credit.
Separate LLVM coverage objects record **492/669 mapped core lines and
18/38 branches**, with zero-count mappings retained. Independent replay
matches **4,263 deterministic Rust/Python requests**, including 641 accepted
private-key decapsulation probes. The 1,887 fresh-randomness operations
encoded in the corpus are counted separately and are not recreated by the
oracle. These results do not establish complete path coverage, constant
time or global erasure; the [M10 study](docs/M10_MOTEUR_ET_QUALIFICATION.md)
classifies the uncovered code.

The [evidence capsule](results/engine/m10-001/) is sealed and its 10,908
members replay successfully, with the file-only mirror adaptation preserved.
The [complete local Windows check](results/engine/m10-verification-001/)
passes with **514 Python tests, none skipped**, Rust tests, formatting,
strict Clippy and the required evidence replays. Its 313 recorded source
and control inputs are identical before and after the check. Same-host
repeat CLI builds match Linux raw bytes and Windows outside the two declared
PE metadata fields; the distribution is qualified internally.

[Fresh hosted CI 43893183494 passes on Windows and Ubuntu](https://github.com/MajidNIMAR/majax_mlkem1536/actions/runs/43893183494)
at tested public commit [`82c63441`](https://github.com/MajidNIMAR/majax_mlkem1536/commit/82c63441d1885c1e348884a2d9442ee48b6eaf03),
with **514 Python tests per OS, none skipped**, Rust/fmt/strict Clippy,
evidence replays and native checks of the original M10 CLI/API consumer.
The [publication receipt](results/publication/r6-m10-001/) links the tested
source to all 37 qualified compilation inputs. The [frozen publication reader](results/publication/r6-m10-controls-001/)
retains 50 exact tested Python Git blobs, passes its four pure tests and
replays that receipt offline. The original M10 Windows CLI
is [promoted locally and checked after copying](results/engine/m10-canonical-002/):
profile, 16 fresh exchanges, 16 rejections and five disabled research-command
refusals pass. The initial hosted fixture failure, its test-only correction
and the first rolled-back promotion attempt are retained in the [M10 study](docs/M10_MOTEUR_ET_QUALIFICATION.md).
These integrations add no fuzzing credit, external audit or global security rating.

<a id="latest-verified-results--m09"></a>

## Historical delivered results — M09

**M09 is an immutable historical delivered milestone, qualified internally.** It introduced fixed-size
borrowed noise roles, operation-level partial-entropy failure checks, direct
message ownership and a scalar NTT with public precomputed twiddles. R1
formats, domains and outputs are unchanged. The final M08 → M09 comparison
contains **40,000 latency observations** across five alternating series:

| Operation | Windows median µs | Linux/WSL median µs |
|---|---:|---:|
| KeyGen | 488.800 → **419.500** (14.18% lower) | 501.062 → **435.257** (13.13% lower) |
| Encaps | 537.750 → **458.900** (14.66% lower) | 553.481 → **475.742** (14.05% lower) |
| Valid Decaps | 663.700 → **564.800** (14.90% lower) | 678.690 → **581.109** (14.38% lower) |
| Rejected Decaps | 662.100 → **564.400** (14.76% lower) | 697.092 → **579.844** (16.82% lower) |

All predefined final KEM latency and observed-memory budgets pass. The
memory panel retains 216 reference observations and adds 216 candidate
observations; KEM touched-stack maxima and requested allocation counters
do not increase. Tables cost 1,020 public bytes and the reviewed transform
frame grows by 16 bytes; these are different memory metrics.

The first vectorized candidate was **rejected for delivery** after a
confirmed Windows ABI secret-copy finding. The corrected scalar candidate
has its own four-image review; removal of that mechanism is bounded to
those images and functions. `black_box` supplies no cryptographic guarantee.

Each host replays 1,000 full vectors, 10,000 rejections, 10,000 independently
checked mutations and 20,000 format inputs; its default-feature consumer
checks 88,576 finite import probes. The new ASan/std-rebuilt-image smoke
records **194.64 CPU seconds**, four post-INIT budgets and no observed defect.
It does not supply new LLVM source coverage or independent replay of its
harvested fuzz corpus. A separate 32,000-observation timing diagnostic has
zero threshold crossings, without proving constant time.

The [M09 study](docs/M09_MOTEUR_CONTRATS_ET_QUALIFICATION.md) preserves the
negative result, corrected images, raw measurements and acquisition/replay
incidents. The [classical ROM seeded-noise sub-lemma](docs/SECURITE_M09.md)
advances a specific security obligation; **C01, QROM and concrete-primitive
security remain open**. [Independent review is prepared](docs/REVUE_EXTERNE_M09.md),
with no external audit claimed. The [complete local check](results/engine/m09-verification-001/)
passes with 438 Python tests, Rust tests, formatting, strict Clippy and the
required evidence replays. The [storage-reader follow-up](results/engine/m09-reader-review-001/)
then passes the 439-test Python suite while preserving all 37 qualified
compilation inputs. These receipts remain separate from the acquisitions.

[Fresh hosted CI passes on Windows and Ubuntu](https://github.com/MajidNIMAR/majax_mlkem1536/actions/runs/43806407492)
at public commit [`fdd323dc`](https://github.com/MajidNIMAR/majax_mlkem1536/commit/fdd323dcf840b0d12fd43a446acffbd0cce83d7b),
with **439 Python tests executed per OS, none skipped**, Rust/fmt/strict
Clippy, the required archive replays and native checks of the original
M09 CLI/default consumer. The [publication receipt](results/publication/r6-m09-001/)
binds 2,138 exported files and canonical Git blobs, the 37 qualified
compilation inputs and the original image hashes. The [frozen offline reader](results/publication/r6-m09-controls-001/)
replays that receipt. The [initial green run](results/publication/r6-m09-initial-001/)
retains one omitted test and the reason a second run was required; its
test-only correction changed no compiled input or scientific evidence.
The [historical qualified packages](docs/DISTRIBUTION_M09.md) remain available.
The original M09 Windows image was copied and
[checked natively after its promotion](results/engine/m09-canonical-001/), with
16 fresh exchanges/rejections and five normal research-command refusals.
These integrations are separate from the frozen measurements and campaigns.

<a id="latest-verified-results--m08"></a>

## Historical delivered results — M08

**M08 remains the immutable previous delivered milestone.** The Rust engine
implements KeyGen, Encaps, Decaps and implicit rejection for the specified
R1 profile. M08 strengthens key import while preserving R1 formats and
outputs. Its measured import medians are:

| Valid key import | Windows, M07 → M08 | Linux/WSL2, M07 → M08 |
|---|---:|---:|
| Public key | 18.900 → **1.400 µs** (**13.50×**) | 19.119 → **1.240 µs** (**15.42×**) |
| Private key | 46.200 → **11.200 µs** (**4.12×**) | 47.122 → **10.936 µs** (**4.31×**) |

These are operation-specific observations on the recorded environments.
The four core KEM operations remain close to M07. The [M08 study](docs/M08_IMPORTS_ET_VALIDATION.md)
retains the full distributions, source and executable identities, and limits:
300,000 latency observations, 2,880 memory observations and 210 passed budgets.

Earlier engine improvements are documented separately: [M06](docs/M06_MESURES_ET_DURCISSEMENT.md)
measured **1.79× / 1.87× / 1.76×** gains for KeyGen / Encaps / valid Decaps
on its Linux panel. [M07](docs/M07_MEMOIRE_ET_VALIDATION.md) reduced observed
decapsulation touched-stack maxima from **23,688 to 13,064 bytes** on Windows
and **23,336 to 12,696 bytes** on Linux; M08 retains those maxima. These
stage-specific results are not combined into a cumulative speedup or a
universal memory bound.

The M08 validation included **352 Python tests per OS**, Rust tests and
fresh Windows/Ubuntu CI; complete regression replay on both measured hosts;
**7,256.67 new CPU seconds of ASan/std-rebuilt fuzzing** without an observed
defect; and **3,156 deterministic requests** matched to the independent Python
reference, including 433 accepted-private-key decapsulation probes.
The LLVM union records **438/604 mapped core lines and 17/36 branches**, with
zero-count mappings retained. The [M08 evidence](results/engine/m08-001/)
and [hosted execution receipts](results/publication/r6-m08-001/) preserve the
scope and raw results.

| Assurance area | Current published status |
|---|---|
| Functional engine and compatibility | Implemented and exercised on Windows/Linux; complete reference corpora match and R1 formats remain compatible |
| Implementation hardening | M10 qualifies removal of two observed stack residues in its four reviewed PC images and completes its new long sanitizer campaign; earlier M08/M09 findings retain their own image scope. Register/ABI/all-PKE erasure and formal constant time remain open |
| Cryptographic security argument | Classical source certificates and ideal calculations are checked; the historical QROM/RC1 composition has open linkage under renewed audit; concrete R1 qualification **C01 remains open** |
| Historical M15 evidence | A public Windows arithmetic/NTT lot supplies 31 SMT obligations, 131,072 checked coefficients and 21 component tests; it is not the latest research milestone, and the broader internal studies are not supplied by that lot |
| External assurance and security rating | A certified global bit rating, NIST category or external cryptographic audit is not established by these artifacts; **1536 denotes the coefficient count** |
| Target qualification | M10 CLI/default-consumer reviews and hosted native checks concern the recorded GNU x86-64 Windows/Linux PC images; M08/M09 retain their own historical scope. Android/ARM requires its own qualification |

The [security status](SECURITY.md) separates the M10 corrections, earlier
M08/M09 findings and the remaining cryptographic obligations.
The [five-point technical review](docs/REVUE_CRITIQUE_M08_CIBLES_ET_CONTRATS.md)
records the Android boundary, noise-domain framing and existing error-order tests.

## Research program and engine architecture

The work connects three areas:

- **Cryptographic research:** construction and parameter analysis, exact
  correctness certificates, conditional security arguments and comparisons
  under declared attack models.
- **Engine development:** KeyGen, Encaps and Decaps in Rust, operating-system
  randomness, typed objects, validated encodings and implicit rejection.
- **Implementation evaluation:** independent Python checks, malformed inputs,
  instrumented diagnostics, compiled-code review and preserved raw benchmarks.

| Component | Current realization | Source or reference |
|---|---|---|
| KEM construction | R1 key generation, encapsulation, decapsulation and implicit rejection | [KEM implementation](crates/kem1536/src/dev_kem.rs) |
| Polynomial arithmetic | Scalar negacyclic NTT in `Z_7681[X]/(X^256 + 1)`, reused transforms and accumulated products | [Arithmetic implementation](crates/kem1536/src/engine_poly.rs) |
| Secret ownership | Typed keys and shared secrets, bounded buffers and explicit zeroizing owners | [Secret storage](crates/kem1536/src/secret_box.rs), [M10 secret-lifecycle review](docs/REVUE_CYCLE_SECRET_M10.md) |
| Independent reference | Separate Python implementation and generic convolution checks | [Python reference](research/kem_r1_reference.py), [certificate/program bridge](docs/LIEN_CERTIFICAT_PROGRAMME_R1.md) |
| Integration | Rust library API, command-line diagnostics and a KEM/HKDF/AEAD consumer example | [Engine guide](docs/MOTEUR_KEM_R1.md), [channel example](examples/r1-channel-demo/README.md) |

R1 uses rank six, modulus **7681**, **CBD(3)** noise, exact canonical
13-bit `u` coefficients and 5-bit compressed `v`. Its serialized objects are:

| R1 object | Bytes |
|---|---:|
| Encapsulation/public key | 2528 |
| Expanded decapsulation/private key | 5088 |
| Ciphertext | 2656 |
| Shared secret | 32 |

**R6 denotes the module rank; 1536 denotes the coefficient count, 6 × 256.**
The implemented R1 identifier, formats and hash domains are defined by its
own specification. R1 is distinct from the standardized FIPS 203 ML-KEM
parameter sets and does not interoperate with them. These names do not
represent a security-bit rating.

This is a separate research project by the author of
[ML-KEM-1024 Forge](https://github.com/MajidNIMAR/mlkem-1024-forge),
the companion repository for standardized ML-KEM parameter sets. R6's
arithmetic and KEM operations are implemented in this repository. The
project is developed independently from Majax Messenger's operational
architecture.

<a id="current-engineering-milestone-m08"></a>

## Previous engineering milestone: M08

M08 replaces polynomial reconstruction during key import with a direct scan
of the canonical 13-bit encoding. It checks all **1,536 coefficients** before
the final decision, preserving R1 formats, domains and error order. The
[M08 study](docs/M08_IMPORTS_ET_VALIDATION.md) records the measured candidate,
the preregistered criteria and the remaining work.

The Windows/Linux comparison retains **300,000 paired latency observations**
and **2,880 memory observations**; all **210 predefined budget checks pass**.
Each of the four reference/candidate API consumers passes **88,576 finite
import probes**, and complete engine regression outputs match. These checks
do not enumerate the full space of keys or ciphertexts.

The sealed review of the four default-feature API consumers contains **124
addressed instruction witnesses**. The candidate images no longer produce
the targeted decoded-coefficient stack copies on the examined invalid-secret
paths. Caller-owned data, ABI save areas, registers and other PKE paths remain
outside that conclusion. Separate inventories identify the candidate CLI
images; the consumer review is not a proof of CLI erasure.

The four long-campaign harnesses have reached their new CPU budgets:
**7,256.67 CPU seconds** in 30 segments, with no observed defect and no
historical time credited. The separate LLVM union covers **438/604 mapped
core lines** and **17/36 branches**, retaining zero-count mappings. The
independent replay matches **3,156 distinct deterministic requests**, including
433 accepted-private-key decapsulation probes. Fresh-randomness operations are
counted separately. An environment interruption preserved the first partial
oracle transcript; only the oracle was resumed with the frozen controller and
replay image. Two qualified delivery packages ship the original inventoried
CLI images. One new repeat build per host matches Linux bytes exactly and
Windows bytes apart from the COFF timestamp/PE checksum. Source, notices and
finite execution receipts are retained. The [complete M08 snapshot](results/engine/m08-001/)
preserves 7,520 files and 428 directories, and its extracted data replay passes;
the full Windows check passes with **352 Python tests**, Rust tests, fmt,
strict Clippy and required data replays. Original-image native checks also
pass locally. [Fresh Windows/Ubuntu CI](https://github.com/MajidNIMAR/majax_mlkem1536/actions/runs/43008567843)
passes on public commit `b0491eb`, with 352 Python tests on each OS and native
execution of the original M07/M08 images. The M08 CLI passes 16 exchanges,
16 rejections and five normal command refusals; its original API consumer
passes a fresh imported-key exchange/rejection and 88,576 probes per OS.
The [hosted integration receipt](results/publication/r6-m08-001/) binds both
source maps (2,024 exported files and Git blobs) to the tested commit. Hosted
native execution and historical measurements retain separate receipts.
The [frozen offline readers](results/publication/r6-m08-controls-001/) make
the hosted receipt replayable from the public repository.
The
[bounded side-information result](docs/REJET_ET_INFORMATION_LATERALE_M08.md)
is already preserved separately: it generalizes the ideal rejection-key
assumption to classical side information, without establishing the entropy
of imported keys or closing the complete KEM security argument.

## Previous engineering milestone: M07

M07 streams coefficient rows through reused operation-owned buffers while
retaining the transformed operands and the **48/55/68** transform counts.
R1 parameters, formats, domains and complete regression outputs remain the same.
The [M07 study](docs/M07_MEMOIRE_ET_VALIDATION.md) compares both versions on
Windows and Linux, using 2,240 memory observations and 80,000 paired latency
observations under criteria fixed before the candidate.

| Operation | Windows touched-stack maximum, M06 → M07, bytes | Linux touched-stack maximum, M06 → M07, bytes |
|---|---:|---:|
| Key generation | 13,392 → 8,144 | 12,824 → 7,208 |
| Encapsulation | 14,808 → 7,672 | 14,536 → 7,400 |
| Valid or rejected decapsulation | 23,688 → 13,064 | 23,336 → 12,696 |

These are **instrumented touched-stack observations**, not universal stack
bounds or the delivered CLI's peak. Private-key import also uses one allocation
instead of two. All predefined budgets pass; Windows key generation is 1.8%
slower at the median in this panel, a result retained alongside the gains.

The [compact M07 evidence](results/engine/m07-001/) preserves new binary reviews,
the full regression receipts, a finite 248.73 CPU-second ASan/std-rebuilt
campaign and Windows/Linux packages with compact compilable source and licenses.
Linux's repeat build is byte-identical; Windows differs only in the COFF
timestamp and PE checksum. Both use the same source path, toolchain and shared
dependency caches; this is not an independent third-party reproduction.
The packages ship the original reviewed binaries. The frozen M07 binaries
retain the import-spill finding documented in [SECURITY](SECURITY.md).
M08's separate consumer review qualifies the targeted correction described
above, with its remaining register/ABI/PKE limits.

## Previous engineering milestone: M06

M06 reuses transformed operands and accumulates rank-six products before
a single inverse transform. Coefficient and NTT representations have
distinct types, and results are written into storage owned by the caller.
The number of transforms per KeyGen/Encaps/Decaps operation changes from
**108/126/144 to 48/55/68**, while preserving R1 formats and outputs on the
complete regression corpora.

The [recorded comparison](docs/M06_MESURES_ET_DURCISSEMENT.md) contains
**60,000 raw observations** in five alternating series on an AMD Ryzen 7
2700 under WSL2 Ubuntu 22.04, with Rust 1.91.1:

| Operation | Median before M06, µs | Median M06, µs | Ratio before/M06 |
|---|---:|---:|---:|
| Key generation | 912.009 | 508.664 | 1.79× |
| Encapsulation | 1045.195 | 560.313 | 1.87× |
| Valid decapsulation | 1207.790 | 686.917 | 1.76× |

These are measurements from the documented machine and harness. All
outliers are retained. The speedup has a storage tradeoff: several static
LLVM stack frames increase. Whole-process RSS is measured separately and
does not establish the engine's dynamic stack peak. The measurement note
preserves the distributions, build inputs, compiler details and limitations.

## Preserved implementation and research evidence

| Evidence | Recorded scope |
|---|---|
| [M08 ideal rejection with classical side information](results/security/m08-rejection-001/) | Ten exact rational panels under explicit conditional independence and guessing-probability assumptions; no quantum side information or concrete SHAKE guarantee |
| [M07 memory, binary, fuzz and delivery evidence](results/engine/m07-001/) | 116/116 budgets pass, complete Windows/Linux output regression, four bounded binary reviews, 32,000 finite timing observations and new finite ASan/std-rebuilt campaign; no global erasure or constant-time proof |
| [R1 reference vectors](results/engine/r1-001/) and [rejection corpus](results/engine/r1-rejections-001/) | 1,000 complete Rust/Python vectors, 10,000 fresh exchanges and 10,000 paired rejection outputs |
| [M06 engine regression and binary review](results/engine/m06-001/) | Complete Windows/Linux equality to the frozen outputs: 1,000 vectors, 10,000 rejections, 10,000 mutations and 20,000 format cases per system; four preserved binary inventories and targeted owner review |
| [M06 instrumented campaign](results/engine/m06-fuzz-001/) | 850.99 CPU seconds with ASan and rebuilt standard library, a separate API supplement, four source-coverage exports and their LLVM union |
| [M06 independent corpus replay](docs/M06_MESURES_ET_DURCISSEMENT.md) | 8,638 deterministic Rust/Python requests match, including 1,545 decapsulation probes with accepted imported private keys; fresh-randomness operations remain a separate harness check |
| [M06 integration receipts](results/engine/m06-verification-001/) | 154 Python tests on Windows, 25 targeted M06 tests on Linux, preserved Rust/Clippy/format checks and evidence replay; the Linux scope is not a new complete project check |
| [Correctness certificate and program bridge](docs/LIEN_CERTIFICAT_PROGRAMME_R1.md) | Exact finite reconstruction and explicit ideal-sampler assumptions linked to the implemented operations |
| [M05 security analysis](docs/SECURITE_CONCRETE_R1_M05.md) and [M06 ideal rejection](docs/REJET_IMPLICITE_R1_M06.md) | Conditional ROM/QROM bounds, query budgets, exact rational panels and explicit remaining obligations |
| [Experimental KEM comparison](docs/COMPARAISON_EXPERIMENTALE_M05.md) | 108 finite estimator outputs across six profiles/problems, with declared rounding proxies and 36 historical cross-checks |

The [M04 review](docs/M04_MOTEUR_NTT_ET_CONTROLES.md) records the earlier
memory correction, NTT introduction and delivery checks. Its
[distribution](docs/DISTRIBUTION_M04.md) and
[direct repository comparison](docs/COMPARAISON_DEPOTS_EXECUTION_M04.md)
retain their original version and measurement scope.

The historical long M03 campaign reached **86,941.20 cumulative CPU
seconds** on its own frozen implementation. Its
[automatic archive](results/engine/m03-fuzz-001/) still requires final
review. That duration is kept separate from the later M06 campaign.

## Run the engine

On Windows, from PowerShell at the repository root:

```powershell
.\scripts\bootstrap.ps1
.\scripts\engine.ps1 self-test
```

On Linux, with `curl` and a C compiler/linker available:

```bash
bash scripts/bootstrap.sh
bash scripts/engine.sh self-test
```

The scripts install Rust **1.91.1** inside this checkout's `.tools/`
directory. The self-test builds the release executable and checks
**16 fresh exchanges and 16 implicit rejections**. Its JSON summary
contains no private key or shared secret.

Build only with `engine.ps1 build` or `engine.sh build`; the executable
is `target/release/kem1536[.exe]`. For 10,000 additional fresh exchanges
and rejection checks:

```powershell
.\scripts\engine.ps1 stress -Count 10000
```

```bash
bash scripts/engine.sh stress 10000
```

The [engine guide](docs/MOTEUR_KEM_R1.md) documents the Rust API. The
[consumer example](examples/r1-channel-demo/README.md) shows how to combine
the KEM's shared secret with HKDF and AEAD for a channel experiment.

## Reproduce the checks

The complete checks require **Python 3.11 or newer** (`python` on Windows,
`python3` on Linux). Setup creates a local virtual environment with
**NumPy 2.3.5** and retrieves hash-pinned external research references.
On Debian/Ubuntu, Python venv support must be available.

```powershell
.\scripts\research-setup.ps1
.\scripts\dev.ps1 check
```

```bash
bash scripts/research-setup.sh
bash scripts/dev.sh check
```

`check` runs formatting, Clippy, Rust and Python tests, the standardized
ML-KEM-1024 comparison and integrity checks over the preserved snapshots.
Its ordinary reference replay uses **16 cases** from each of the large
R1 corpora. Full-corpus commands and their retained results are documented
in the engine and hardening guides. Evidence verifiers recompute retained
data; they do not rerun long campaigns or benchmarks as part of every check.

The published CI baseline passed on fresh GitHub-hosted **Windows and
Ubuntu** runners for [revision 75c26f6](https://github.com/MajidNIMAR/majax_mlkem1536/commit/75c26f668a99cf0676a01494bc33a7c99a193803),
with **95 Python tests** per platform. Its
[CI run](https://github.com/MajidNIMAR/majax_mlkem1536/actions/runs/40210986511)
and [logs](results/publication/portability-001/)
preserve that historical result. The M04–M06 evidence above records
subsequent development and validation; each snapshot retains its own scope.
Current public workflow results for the revision under test are available
in the [repository's Actions tab](https://github.com/MajidNIMAR/mlkem-1536-core/actions).

The **M07** source passed the complete checks on fresh Windows and Ubuntu
runners at commit `97d776c`, with **227 Python tests per platform**, Rust
default/all-feature tests, strict Clippy, formatting, evidence replay and
fresh engine self-tests. Each runner then executed its **original preserved
M07 package**, checking 16 exchanges, 16 rejections and five normally rejected
research commands. The [successful run](https://github.com/MajidNIMAR/majax_mlkem1536/actions/runs/42936652940)
and [retained records](results/publication/r6-m07-001/) bind this to the exact
revision and original binary hashes. Historical campaigns/measurements are
data replays; the native package self-tests are fresh. The documentation
closure preserves the tested executable source, controls and evidence.

The earlier **MAJAX R6 / M06** source passed the full checks on fresh
Windows and Ubuntu runners at [revision feaeef2](https://github.com/MajidNIMAR/majax_mlkem1536/commit/feaeef2d027b9f769c3623d92408fa2cb09e28b2),
with **166 Python tests per platform**, Rust tests, formatting, strict
Clippy, evidence replay and engine self-tests. The
[successful main-branch run](https://github.com/MajidNIMAR/majax_mlkem1536/actions/runs/42906288492)
and [retained receipts](results/publication/r6-m06-001/)
bind those results to the exact public source. The snapshot also verifies
1,882 exported files and their canonical public Git blobs against the
source provenance. These checks replay the archived campaigns and
measurements; they do not start new fuzzing or benchmark campaigns.
The subsequent publication of these receipts changes documentation and
evidence only.

## Security and research status

MLKEM-1536 Core is an **experimental research implementation** intended for analysis,
reproducibility and independent review. Parameter selection and cryptanalysis
continue. The correctness certificates and conditional ROM/QROM arguments
retain their stated assumptions. At the historical M15 checkpoint, a
sufficient conditional margin was recorded under its declared assumptions.
Later work through M28 and the unnumbered C01 studies has not established
the exact fixed-function security argument, final quantitative assumptions
or complete comparison. Formal constant-time execution, complete erasure of secret
copies, an external security audit and standardization remain future work.
The available evidence does not establish a global security-bit rating or
production-security guarantee. See [SECURITY.md](SECURITY.md).

## Research record and next work

- [Research report](docs/RAPPORT_RECHERCHE.md) and [research journal](docs/JOURNAL_RECHERCHE.md)
- [Engine roadmap](docs/FEUILLE_DE_ROUTE_MOTEUR.md)
- [Initial requirements](CAHIER_DES_CHARGES_KEM_1536.md) and [R1 specification](docs/SPECIFICATION_DEV_Q7681_R1.md)
- [Detailed context](docs/CONTEXTE_RECHERCHE.md) and [development guide](docs/DEVELOPPEMENT.md)
- [Publication provenance](docs/PUBLICATION_GITHUB.md)

Research notes are currently maintained in French. The historical P0
candidate and twenty J2 snapshots preserve the original hypotheses,
negative results and decisions. Current work focuses on the quantitative
security assumptions, concrete-primitive and correctness populations,
matched security comparisons and stronger implementation guarantees.
See the [current C01 status](docs/ETAT_RECHERCHE_C01.md) and the
[historical M15 evidence boundary](docs/ETAT_RECHERCHE_M15.md).

## License and attribution

Original project contributions are licensed under **Apache-2.0**.
Third-party material retains its own terms; see [NOTICE](NOTICE) and
[THIRD_PARTY_NOTICES.md](THIRD_PARTY_NOTICES.md). The local workspace name
`NIST` does not indicate institutional affiliation.
