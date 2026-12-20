(* Four exact correction terms of R1_Source_FO_FullBound, under explicit
   termination and pointwise-noise premises.  No numerical noise bound. *)
require import AllCore R1_Correction_Bad_Marginal R1_Source_FO_FullBound
  R1_FO_Explicit R1_FO_KEM_Operations R1_FO_Prephase_Envelope
  R1_Eager_CCA_Direct R1_Source_Bad R1_Source_Prephase_AFree
  R1_Source_PreHit_Game R1_Correction_Marginal R1_Codec_Prephase_Budget
  R1_Source_FO_Composition.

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

lemma corr4_find_ll : islossless Corr4.find.
proof.
by islossless.
qed.

lemma four_fo_correction_terms_le_bad &m :
  islossless Corr1.find =>
  islossless Corr2.find =>
  islossless Corr3.find =>
  (2 * R1_FO_Codec_Adapter.cap_q + 3)%r *
    Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,Corr1).main() @ &m : res] +
  (2 * R1_FO_Codec_Adapter.cap_q + 3)%r *
    Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,Corr2).main() @ &m : res] +
  (2 * R1_FO_Codec_Adapter.cap_q + 3)%r *
    Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,Corr3).main() @ &m : res] +
    Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,Corr4).main() @ &m : res]
  <= R1_FO_Codec_Adapter.cap_Q%r *
    Pr[BadAlone.main() @ &m : res].
proof.
move=> ll1 ll2 ll3.
have hbad : forall (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke)
  (m r : R1_PKE_Codec_Semantics.bytes32),
  R1_PKE_Codec_Semantics.dec_total sk
    (R1_PKE_Codec_Semantics.enc_total r pk m) <> Some m =>
  R1_Correction_Bad_Marginal.bad_noise pk sk r.
+ by move=> pk sk m r; apply R1_Correction_Bad_Marginal.exact_bad_pointwise.
have h1 := fo_correctness_le_bad Corr1 &m ll1 hbad.
have h2 := fo_correctness_le_bad Corr2 &m ll2 hbad.
have h3 := fo_correctness_le_bad Corr3 &m ll3 hbad.
have h4 := fo_correctness_le_bad Corr4 &m corr4_find_ll hbad.
rewrite /R1_FO_Codec_Adapter.cap_Q /R1_FO_Codec_Adapter.cap_q.
by smt().
qed.

end section.
