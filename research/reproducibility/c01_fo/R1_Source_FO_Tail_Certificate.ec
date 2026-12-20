(* Full FO source bound with exact honest marginal, 25-output distinction
   and a stated upper bound on the signed ideal CBD tail. This remains a
   conditional classical random-oracle statement, not fixed SHAKE. *)
require import AllCore List R1_Source_FO_FullBound R1_Correction_FO_Four
  R1_Honest_Bad_Conditional R1_Correction_Bad_Marginal
  R1_FO_Explicit R1_FO_KEM_Operations R1_FO_Prephase_Envelope
  R1_Eager_CCA_Direct R1_Source_Bad R1_Source_Prephase_AFree
  R1_Source_PreHit_Game R1_Correction_Marginal R1_Codec_Prephase_Budget
  R1_Source_FO_Composition R1_PKE_Codec_Semantics R1_KEM_Control
  R1_FO_Codec_Adapter R1_Source_FO_Bad_Composed
  R1_FO_Bad_Ideal_Gap R1_Ideal_N_Bad_Law
  R1_Source_FO_Ideal_Certificate
  R1_Honest_Bad_Exact_Law R1_N25_PRG_Game
  R1_CBD_Bad_Five_Draw_Law R1_CBD_Bad_Probability.

section.
declare module C <: TwoStageAdv
  {-PreQueryLog,-UBState,-BBState,-BadState,-PreState,
   -R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO,
   -R1_FO_Codec_Adapter.R1_FO.FO_K,
   -R1_FO_Codec_Adapter.R1_FO.KEMROM.RO.RO,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OW_CPA,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.BOWp,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWL_CPA,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.FRO,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.OW_PCVA,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.Correctness_Adv1,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.B,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.CountO,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.Gm,
   -R1_FO_Codec_Adapter.R1_FO.UU.TT.O_AdvOW,
   -R1_FO_Codec_Adapter.R1_FO.UU.RF.RF,
   -R1_FO_Codec_Adapter.R1_FO.UU.PseudoRF.PRF,
   -R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.RO1.RO,
   -R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.RO1.FRO,
   -R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.RO2.RO,
   -R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.RO2.FRO,
   -R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.CCA,
   -R1_FO_Codec_Adapter.R1_FO.UU.CountHx2,
   -R1_FO_Codec_Adapter.R1_FO.UU.RO1E.FunRO,
   -R1_FO_Codec_Adapter.R1_FO.UU.UU2,
   -R1_FO_Codec_Adapter.R1_FO.UU.H2,
   -R1_FO_Codec_Adapter.R1_FO.UU.Gm2,
   -R1_FO_Codec_Adapter.R1_FO.UU.Gm3,
   -R1_FO_Codec_Adapter.R1_FO.UU.H2BOWMod,
   -R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA,
   -R1_FO_Codec_Adapter.R1_FO.B1x2}.

module Corr1 = R1_FO_Codec_Adapter.R1_FO.UU.TT.B(
  R1_FO_Codec_Adapter.R1_FO.UU.BUUC(
    R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C))),
  R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO).
module Corr2 = R1_FO_Codec_Adapter.R1_FO.UU.TT.B(
  R1_FO_Codec_Adapter.R1_FO.UU.BUUCI(
    R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C))),
  R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO).
module Corr3 = R1_FO_Codec_Adapter.R1_FO.UU.TT.B(
  R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvCorr(
    R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
      R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C)))),
  R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO).
module Corr4 = R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.BOWp(
  R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
  R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOW(
    R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
      R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C))))).


lemma source_fo_tail_certificate &m
  (cap time_budget memory_budget : int) (eps_N tail_bound : real) :
  0 <= cap =>
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-C})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-C}),
    islossless O.dec => islossless H.get =>
    islossless C(H,O).pre /\ islossless C(H,O).post) =>
  islossless UnblockedBad(C).W.post =>
  (forall (pk : publickey),
    R1_FO_Codec_Adapter.hash_publickey pk =
      R1_KEM_Control.hash_publickey pk) =>
  (forall (z : bytes32) (c : ciphertext),
    R1_FO_Codec_Adapter.reject_key z c =
      R1_KEM_Control.reject_j z c) =>
  (forall (RO0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(C)})
          (O0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA_ORC
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(C)}),
    hoare[PrephaseEnvelope(C,R1_FO_Codec_Adapter.R1_FO.CountH(RO0),O0).guess :
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= R1_FO_Codec_Adapter.cap_q]) =>
  (forall (H0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle{-PrephaseEnvelope(C)})
          (O <: R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.CCA_ORC
                 {-PrephaseEnvelope(C)}),
    islossless O.dec => islossless H0.get =>
    islossless PrephaseEnvelope(C,H0,O).guess) =>
  islossless Corr1.find =>
  islossless Corr2.find =>
  islossless Corr3.find =>
  0 <= time_budget => 0 <= memory_budget =>
  0%r <= eps_N =>
  R1_N25_PRG_Game.admissible25 R1_Ideal_N_Bad_Law.bad_eta
    time_budget memory_budget =>
  (forall test, R1_N25_PRG_Game.admissible25 test
      time_budget memory_budget =>
    Pr[R1_N25_PRG_Game.Fixed25.main(test) @ &m : res] -
    Pr[R1_N25_PRG_Game.Ideal25.main(test) @ &m : res] <= eps_N) =>
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res] <= tail_bound =>
  `|Pr[FullPre(C).main() @ &m : res] - 1%r/2%r| <=
    2%r * `|Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.BL(
          R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOW(
            R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
              R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C))))))).main()
      @ &m : res] - 1%r/2%r| +
    2%r * `|Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOWL_query(
          R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
            R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C)))))).main()
      @ &m : res] - 1%r/2%r| +
    (R1_FO_Codec_Adapter.cap_Q + 1)%r *
      (tail_bound + R1_PreChallenge_Hit.eps_msg + eps_N) +
    `|Pr[R1_FO_Codec_Adapter.R1_FO.UU.J.IND(
      R1_FO_Codec_Adapter.R1_FO.UU.PseudoRF.PRF,
      R1_FO_Codec_Adapter.R1_FO.UU.D(
        R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C)))).main()
      @ &m : res] -
      Pr[R1_FO_Codec_Adapter.R1_FO.UU.J.IND(
      R1_FO_Codec_Adapter.R1_FO.UU.RF.RF,
      R1_FO_Codec_Adapter.R1_FO.UU.D(
        R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C)))).main()
      @ &m : res]| +
    2%r * (2 * R1_FO_Codec_Adapter.cap_q + 2)%r *
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.eps_msg +
    cap%r * R1_PreChallenge_Hit.eps_msg +
    Pr[R1PreHitGame(C).main() @ &m : !(size PreQueryLog.qs <= cap)].
proof.
move=> cap_nonneg A_ll post_ll hpk hj A_count A_guess_ll ll1 ll2 ll3
  htime hmemory heps hadmiss hprg htail.
have htable := R1_Honest_Bad_Exact_Law.honest_bad_marginal &m.
have hgap_actual := R1_N25_PRG_Game.prg25_bad_gap &m
  time_budget memory_budget eps_N htime hmemory heps hadmiss hprg.
have hgap :
  Pr[R1_Correction_Bad_Marginal.BadAlone.main() @ &m : res] -
  Pr[R1_Ideal_N_Bad_Law.SeededKG.main() @ &m : res.`2] <= eps_N.
+ rewrite (R1_FO_Actual_Law.fo_actual_direct_prob &m).
  exact hgap_actual.
have hcert := R1_CBD_Bad_Five_Draw_Law.badalone_le_certified_tail
  &m tail_bound htail.
exact (R1_Source_FO_Ideal_Certificate.source_fo_ideal_certificate
  C &m cap eps_N tail_bound cap_nonneg A_ll post_ll hpk hj A_count
  A_guess_ll ll1 ll2 ll3 htable heps hgap hcert).
qed.

end section.
