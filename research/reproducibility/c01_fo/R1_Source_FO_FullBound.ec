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
   -R1_FO_Codec_Adapter.R1_FO.B1x2}.

lemma source_fo_full_conditional &m (cap : int) :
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
  `|Pr[FullPre(A).main() @ &m : res] - 1%r/2%r| <=
    2%r * `|Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.BL(
          R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOW(
            R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
              R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A))))))).main()
      @ &m : res] - 1%r/2%r| +
    2%r * `|Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
      R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
      R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.OWvsIND.Bowl(
        R1_FO_Codec_Adapter.R1_FO.UU.TT.AdvOWL_query(
          R1_FO_Codec_Adapter.R1_FO.UU.BUUOWMod(
            R1_FO_Codec_Adapter.R1_FO.B1x2(PrephaseEnvelope(A)))))).main()
      @ &m : res] - 1%r/2%r| +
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
move=> cap_nonneg A_ll post_ll hpk hj A_count A_guess_ll.
have htri := source_to_fo_triangle A &m cap
  cap_nonneg A_ll post_ll hpk hj.
have hfo := R1_FO_Codec_Adapter.R1_FO.conclusion_fo_mlkem
  (PrephaseEnvelope(A)) &m _ _ _ _ _ _ _ A_count A_guess_ll.
+ by rewrite /R1_FO_Codec_Adapter.cap_q.
+ by rewrite /R1_FO_Codec_Adapter.cap_q.
+ by rewrite /R1_FO_Codec_Adapter.cap_q.
+ by trivial.
+ by trivial.
+ by trivial.
+ exact R1_FO_Codec_Adapter.fo_cardinal_premise.
by smt().
qed.

end section.
