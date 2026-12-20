(* Multi-output hidden-seed distinction interface. The admissibility
   and advantage premises are obligations, not axioms or proved bounds. *)
require import AllCore R1_PKE_Codec_Semantics R1_Seeded_Correction
  R1_Ideal_N_Bad_Law R1_FO_Actual_Law R1_FO_Actual_Ideal_Gap
  R1_Correction_Bad_Marginal R1_PreChallenge_Hit.

module Fixed25 = {
  proc main(test : R1_PKE_Algebra.vector -> R1_PKE_Algebra.vector ->
    R1_PKE_Algebra.vector -> R1_PKE_Algebra.vector ->
    R1_PKE_Algebra.poly -> bool) : bool = {
    var d, coins : R1_PKE_Codec_Semantics.bytes32;
    d <$ R1_FO_Codec_Adapter.d32;
    coins <$ R1_FO_Codec_Adapter.d32;
    return test
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand d).`2 0)
      (R1_PKE_Codec_Semantics.noise_vector
        (R1_PKE_Codec_Semantics.kg_expand d).`2 6)
      (R1_PKE_Codec_Semantics.noise_vector coins 0)
      (R1_PKE_Codec_Semantics.noise_vector coins 6)
      (R1_PKE_Codec_Semantics.noise_poly coins 12);
  }
}.

module Ideal25 = {
  proc main(test : R1_PKE_Algebra.vector -> R1_PKE_Algebra.vector ->
    R1_PKE_Algebra.vector -> R1_PKE_Algebra.vector ->
    R1_PKE_Algebra.poly -> bool) : bool = {
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    s <$ R1_Seeded_Correction.dnoise_vector;
    e <$ R1_Seeded_Correction.dnoise_vector;
    r <$ R1_Seeded_Correction.dnoise_vector;
    e1 <$ R1_Seeded_Correction.dnoise_vector;
    e2 <$ R1_Seeded_Correction.dnoise_poly;
    return if sigma = coins then test s e s e e2
      else test s e r e1 e2;
  }
}.

equiv fixed25_bad_equiv :
  Fixed25.main ~ R1_FO_Actual_Law.ActualDirect.main :
  test{1} = R1_Ideal_N_Bad_Law.bad_eta ==> ={res}.
proof.
proc.
by auto => />.
qed.

equiv ideal25_bad_equiv :
  Ideal25.main ~ R1_Ideal_N_Bad_Law.SeededKG.main :
  test{1} = R1_Ideal_N_Bad_Law.bad_eta ==> res{1} = res{2}.`2.
proof.
proc.
by auto => />; smt().
qed.

lemma fixed25_bad_prob &m :
  Pr[Fixed25.main(R1_Ideal_N_Bad_Law.bad_eta) @ &m : res] =
  Pr[R1_FO_Actual_Law.ActualDirect.main() @ &m : res].
proof.
by byequiv fixed25_bad_equiv => //.
qed.

lemma ideal25_bad_prob &m :
  Pr[Ideal25.main(R1_Ideal_N_Bad_Law.bad_eta) @ &m : res] =
  Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2].
proof.
by byequiv ideal25_bad_equiv => //.
qed.

(* External resource accounting must establish membership for the
   concrete bad test. The game itself fixes 12+13 noise outputs. *)
op admissible25 :
  (R1_PKE_Algebra.vector -> R1_PKE_Algebra.vector ->
   R1_PKE_Algebra.vector -> R1_PKE_Algebra.vector ->
   R1_PKE_Algebra.poly -> bool) -> int -> int -> bool.

lemma prg25_bad_gap &m (time_budget memory_budget : int) (eps_N : real) :
  0 <= time_budget => 0 <= memory_budget => 0%r <= eps_N =>
  admissible25 R1_Ideal_N_Bad_Law.bad_eta time_budget memory_budget =>
  (forall test, admissible25 test time_budget memory_budget =>
    Pr[Fixed25.main(test) @ &m : res] -
    Pr[Ideal25.main(test) @ &m : res] <= eps_N) =>
  Pr[R1_FO_Actual_Law.ActualDirect.main() @ &m : res] -
    Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N.
proof.
move=> _ _ _ hadmiss hprg.
have h := hprg R1_Ideal_N_Bad_Law.bad_eta hadmiss.
rewrite (fixed25_bad_prob &m) (ideal25_bad_prob &m) in h.
exact h.
qed.

lemma fo_prg25_bad_bound &m (time_budget memory_budget : int)
  (eps_N : real) :
  0 <= time_budget => 0 <= memory_budget => 0%r <= eps_N =>
  admissible25 R1_Ideal_N_Bad_Law.bad_eta time_budget memory_budget =>
  (forall test, admissible25 test time_budget memory_budget =>
    Pr[Fixed25.main(test) @ &m : res] -
    Pr[Ideal25.main(test) @ &m : res] <= eps_N) =>
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] <=
    Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] +
    R1_PreChallenge_Hit.eps_msg + eps_N.
proof.
move=> htime hmemory heps hadmiss hprg.
have hgap := prg25_bad_gap &m time_budget memory_budget eps_N
  htime hmemory heps hadmiss hprg.
exact (R1_FO_Actual_Ideal_Gap.fo_actual_ideal_gap &m eps_N heps hgap).
qed.
