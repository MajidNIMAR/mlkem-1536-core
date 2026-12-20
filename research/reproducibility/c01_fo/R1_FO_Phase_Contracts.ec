(* Universal lifts of the two-phase resource and termination contracts. *)
require import AllCore R1_FO_Explicit R1_FO_Codec_Adapter
  R1_FO_Prephase_Envelope R1_Codec_Prephase_Budget.

section.
declare module A <: TwoStageAdv.

lemma fo_count_from_phase_contracts :
  R1_Codec_Prephase_Budget.qpre_h +
    R1_Codec_Prephase_Budget.qpost_h <= R1_FO_Codec_Adapter.cap_q =>
  (forall (RO0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)})
          (O0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA_ORC
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)}),
    hoare[A(R1_FO_Codec_Adapter.R1_FO.CountH(RO0),O0).pre :
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h <=
        R1_Codec_Prephase_Budget.qpre_h]) =>
  (forall (RO0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)})
          (O0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA_ORC
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)}),
    hoare[A(R1_FO_Codec_Adapter.R1_FO.CountH(RO0),O0).post :
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h <=
        R1_Codec_Prephase_Budget.qpre_h ==>
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h <=
        R1_Codec_Prephase_Budget.qpre_h +
        R1_Codec_Prephase_Budget.qpost_h]) =>
  (forall (RO0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)})
          (O0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA_ORC
                   {-R1_FO_Codec_Adapter.R1_FO.CountH,-PrephaseEnvelope(A)}),
    hoare[PrephaseEnvelope(A,R1_FO_Codec_Adapter.R1_FO.CountH(RO0),O0).guess :
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
      R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= R1_FO_Codec_Adapter.cap_q]).
proof.
move=> hsum hpre hpost RO0 O0.
exact (codec_wrapper_cap A RO0 O0 hsum
  (hpre RO0 O0) (hpost RO0 O0)).
qed.

lemma fo_lossless_from_phase_contracts :
  (forall (H0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle{-PrephaseEnvelope(A)})
          (O <: R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.CCA_ORC
                 {-PrephaseEnvelope(A)}),
    islossless O.dec => islossless H0.get =>
    islossless A(H0,O).pre /\ islossless A(H0,O).post) =>
  (forall (H0 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle{-PrephaseEnvelope(A)})
          (O <: R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.CCA_ORC
                 {-PrephaseEnvelope(A)}),
    islossless O.dec => islossless H0.get =>
    islossless PrephaseEnvelope(A,H0,O).guess).
proof.
move=> hall H0 O llO llH.
have [hpre hpost] := hall H0 O llO llH.
exact (codec_wrapper_lossless_x2 A H0 O hpre hpost).
qed.

end section.
