require import R1_CPA_FO_Instantiate R1_Source_FO_Coeff_Certificate
  R1_CPA_FO_Coeff_Instantiate R1_MGF_Ideal_Correction
  R1_MGF_Symmetric_Moment R1_MGF_Atomic_CBD R1_Real_Factor256.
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
  R1_CBD_Bad_Five_Draw_Law R1_CBD_Bad_Probability
  R1_Source_FO_Tail_Certificate R1_Byte_Bad_Union.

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
   -R1_FO_Codec_Adapter.R1_FO.B1x2,
   -R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH,
   -R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH_PRG}.

module CPA1 = R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
  R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.BL(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOW(
      R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
        R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C)))))).

module CPA2 = R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
  R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOWL_query(
    R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
      R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(C))))).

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


lemma source_fo_mgf_eight_term_certificate &m
  (cap time_budget memory_budget : int) (eps_N bound z : real) :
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
  1%r <= z =>
  2%r * 256%r *
    (R1_MGF_Symmetric_Moment.product_moment_expr z ^ 3072 *
      R1_MGF_Atomic_CBD.cbd3_poly z) <=
    bound * z ^ 1800 =>
  islossless CPA1.guess => islossless CPA1.choose =>
  islossless CPA2.guess => islossless CPA2.choose =>
  `|Pr[FullPre(C).main() @ &m : res] - 1%r/2%r| <=
    2%r * (
`| Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B1(CPA1)).main(false,false) @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B1(CPA1)).main(false,true) @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B2(CPA1)).main(true,false) @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B2(CPA1)).main(true,true) @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.PRG_KG.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_KG.PRGr,
       R1_Hash_PKE_Clone.R1Hash.D_KG(CPA1)).main() @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.PRG_KG.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_KG.PRGi,
       R1_Hash_PKE_Clone.R1Hash.D_KG(CPA1)).main() @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.PRG_ENC.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_ENC.PRGr,
       R1_Hash_PKE_Clone.R1Hash.D_ENC(CPA1)).main() @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.PRG_ENC.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_ENC.PRGi,
       R1_Hash_PKE_Clone.R1Hash.D_ENC(CPA1)).main() @ &m : res] |
    ) +
    2%r * (
`| Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B1(CPA2)).main(false,false) @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B1(CPA2)).main(false,true) @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B2(CPA2)).main(true,false) @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B2(CPA2)).main(true,true) @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.PRG_KG.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_KG.PRGr,
       R1_Hash_PKE_Clone.R1Hash.D_KG(CPA2)).main() @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.PRG_KG.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_KG.PRGi,
       R1_Hash_PKE_Clone.R1Hash.D_KG(CPA2)).main() @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.PRG_ENC.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_ENC.PRGr,
       R1_Hash_PKE_Clone.R1Hash.D_ENC(CPA2)).main() @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.PRG_ENC.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_ENC.PRGi,
       R1_Hash_PKE_Clone.R1Hash.D_ENC(CPA2)).main() @ &m : res] |
    ) +
    (R1_FO_Codec_Adapter.cap_Q + 1)%r *
      (bound + R1_PreChallenge_Hit.eps_msg + eps_N) +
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
move=> cap_nonneg A_ll post_ll hpk hj A_count A_guess_ll
  ll1 ll2 ll3 htime hmemory heps hadmiss hprg hz hnum
  hg1 hc1 hg2 hc2.
have hmu := R1_MGF_Symmetric_Moment.abstract_tail_from_finite_moment_bound
  z bound hz hnum.
have hcoeff : forall i, 0 <= i < 256 =>
  Pr[R1_Byte_Bad_Union.ByteSignedArray.main() @ &m :
    R1_Byte_Bad_Union.outside res i] <= bound / 256%r.
+ move=> i hi.
  rewrite /R1_Byte_Bad_Union.outside.
  have heq := R1_MGF_Ideal_Correction.byte_coefficient_abstract
    &m i (fun x => x < -1799 \/ 1799 < x) hi.
  rewrite heq.
  by smt().
have hcert := R1_CPA_FO_Coeff_Instantiate.source_fo_coeff_hash_certificate
  C &m cap time_budget memory_budget eps_N (bound / 256%r)
  cap_nonneg A_ll post_ll hpk hj A_count A_guess_ll
  ll1 ll2 ll3 htime hmemory heps hadmiss hprg hcoeff
  hg1 hc1 hg2 hc2.
rewrite R1_Real_Factor256.factor256 in hcert.
exact hcert.
qed.

end section.

