(* Cumulative direct-H query budget for the codec FO clone. *)
require import AllCore R1_FO_Codec_Adapter R1_FO_Prephase_Envelope.

op qpre_h, qpost_h : int.

section.
declare module A <: TwoStageAdv.
declare module H <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle.
declare module O <: R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA_ORC.

lemma codec_wrapper_count :
  hoare[A(R1_FO_Codec_Adapter.R1_FO.CountH(H),O).pre :
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h] =>
  hoare[A(R1_FO_Codec_Adapter.R1_FO.CountH(H),O).post :
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h ==>
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h + qpost_h] =>
  hoare[PrephaseEnvelope(A,R1_FO_Codec_Adapter.R1_FO.CountH(H),O).guess :
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h + qpost_h].
proof.
move=> hpre hpost.
proc.
call hpost.
call hpre.
by auto.
qed.

lemma codec_wrapper_lossless :
  islossless A(H,O).pre =>
  islossless A(H,O).post =>
  islossless PrephaseEnvelope(A,H,O).guess.
proof.
move=> hpre hpost.
proc.
call hpost.
call hpre.
by auto.
qed.

lemma codec_wrapper_cap :
  qpre_h + qpost_h <= R1_FO_Codec_Adapter.cap_q =>
  hoare[A(R1_FO_Codec_Adapter.R1_FO.CountH(H),O).pre :
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h] =>
  hoare[A(R1_FO_Codec_Adapter.R1_FO.CountH(H),O).post :
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h ==>
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= qpre_h + qpost_h] =>
  hoare[PrephaseEnvelope(A,R1_FO_Codec_Adapter.R1_FO.CountH(H),O).guess :
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h = 0 ==>
    R1_FO_Codec_Adapter.R1_FO.CountH.c_h <= R1_FO_Codec_Adapter.cap_q].
proof.
move=> hsum hpre hpost.
proc.
call hpost.
call hpre.
by auto => />; smt().
qed.

end section.

(* The termination oracle in the imported FO bound is the x2 CCA oracle. *)
section.
declare module B <: TwoStageAdv.
declare module H2 <: R1_FO_Codec_Adapter.R1_FO.KEMROM.POracle.
declare module O2 <: R1_FO_Codec_Adapter.R1_FO.UU.KEMROMx2.CCA_ORC.

lemma codec_wrapper_lossless_x2 :
  islossless B(H2,O2).pre =>
  islossless B(H2,O2).post =>
  islossless PrephaseEnvelope(B,H2,O2).guess.
proof.
move=> hp hpo.
exact (codec_wrapper_lossless B H2 O2 hp hpo).
qed.
end section.
