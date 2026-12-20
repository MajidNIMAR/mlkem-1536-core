require import R1_CPA_Cross_Clone R1_Source_FO_FullBound.
(* Conditional full source-to-FO bound for the two-stage R1 game. *)
require import AllCore List R1_PKE_Codec_Semantics R1_KEM_Control
  R1_FO_Explicit R1_FO_Codec_Adapter R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_Bad R1_Source_Prephase_AFree R1_Source_PreHit_Game
  R1_Correction_Marginal R1_Codec_Prephase_Budget
  R1_Source_FO_Composition.
require R1_PreChallenge_Hit.

section.
declare module A <: TwoStageAdv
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
        R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A)))))).

module CPA2 = R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
  R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOWL_query(
    R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
      R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A))))).

lemma cpa1_four_term_bound &m :
  islossless CPA1.guess => islossless CPA1.choose =>
  `| Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
       R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,CPA1).main() @ &m : res] -
     1%r / 2%r | <=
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
       R1_Hash_PKE_Clone.R1Hash.D_ENC(CPA1)).main() @ &m : res] |.
proof.
by exact (R1_CPA_Cross_Clone.fo_r1_cpa_four_term_bound CPA1 &m).
qed.


lemma cpa2_four_term_bound &m :
  islossless CPA2.guess => islossless CPA2.choose =>
  `| Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
       R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,CPA2).main() @ &m : res] -
     1%r / 2%r | <=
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
       R1_Hash_PKE_Clone.R1Hash.D_ENC(CPA2)).main() @ &m : res] |.
proof.
by exact (R1_CPA_Cross_Clone.fo_r1_cpa_four_term_bound CPA2 &m).
qed.


lemma source_fo_full_hash_bound &m (cap : int) :
  0 <= cap =>
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-A})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-A}),
    islossless O.dec => islossless H.get =>
    islossless A(H,O).pre /\ islossless A(H,O).post) =>
  islossless UnblockedBad(A).W.post =>
  (forall (pk : publickey),
    R1_FO_Codec_Adapter.hash_publickey pk =
      R1_KEM_Control.hash_publickey pk) =>
  (forall (z : bytes32) (c : ciphertext),
    R1_FO_Codec_Adapter.reject_key z c =
      R1_KEM_Control.reject_j z c) =>
  (forall (RO0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)})
          (O0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA_ORC
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)}),
    hoare[PrephaseEnvelope(A,R1_FO_Codec_Adapter.R1_FO.CountH(RO0),O0).guess :
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= R1_FO_Codec_Adapter.cap_q]) =>
  (forall (H0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle{-PrephaseEnvelope(A)})
          (O <: R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.CCA_ORC
                 {-PrephaseEnvelope(A)}),
    islossless O.dec => islossless H0.get =>
    islossless PrephaseEnvelope(A,H0,O).guess) =>
  islossless CPA1.guess => islossless CPA1.choose =>
  islossless CPA2.guess => islossless CPA2.choose =>
  `|Pr[FullPre(A).main() @ &m : res] - 1%r/2%r| <=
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
    (2 * R1_FO_Codec_Adapter.cap_q + 3)%r *
      Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
        R1_FO_Codec_Adapter.R1_FO.UU.TT.B(
          R1_FO_Codec_Adapter.R1_FO.UU.BUUC(
            R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A))),
          R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO)).main()
        @ &m : res] +
    (2 * R1_FO_Codec_Adapter.cap_q + 3)%r *
      Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
        R1_FO_Codec_Adapter.R1_FO.UU.TT.B(
          R1_FO_Codec_Adapter.R1_FO.UU.BUUCI(
            R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A))),
          R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO)).main()
        @ &m : res] +
    (2 * R1_FO_Codec_Adapter.cap_q + 3)%r *
      Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
        R1_FO_Codec_Adapter.R1_FO.UU.TT.B(
          R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvCorr(
            R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
              R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A)))),
          R1_FO_Codec_Adapter.R1_FO.UU.TT.PKEROM.RO.RO)).main()
        @ &m : res] +
    Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Correctness_Adv(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.BOWp(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
        R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOW(
          R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
            R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A)))))).main()
      @ &m : res] +
    `|Pr[R1_FO_Codec_Adapter.R1_FO.UU.J.IND(
      R1_FO_Codec_Adapter.R1_FO.UU.PseudoRF.PRF,
      R1_FO_Codec_Adapter.R1_FO.UU.D(
        R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A)))).main()
      @ &m : res] -
      Pr[R1_FO_Codec_Adapter.R1_FO.UU.J.IND(
      R1_FO_Codec_Adapter.R1_FO.UU.RF.RF,
      R1_FO_Codec_Adapter.R1_FO.UU.D(
        R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A)))).main()
      @ &m : res]| +
    2%r * (2 * R1_FO_Codec_Adapter.cap_q + 2)%r *
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.eps_msg +
    Pr[R1HonestCorr.main() @ &m : res] +
    cap%r * R1_PreChallenge_Hit.eps_msg +
    Pr[R1PreHitGame(A).main() @ &m : !(size PreQueryLog.qs <= cap)].
proof.
move=> cap_nonneg A_ll post_ll hpk hj A_count A_guess_ll
        hg1 hc1 hg2 hc2.
have hfull := R1_Source_FO_FullBound.source_fo_full_conditional A &m cap
  cap_nonneg A_ll post_ll hpk hj A_count A_guess_ll.
have h1 := cpa1_four_term_bound &m hg1 hc1.
have h2 := cpa2_four_term_bound &m hg2 hc2.
by smt().
qed.

end section.
