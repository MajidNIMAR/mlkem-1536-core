(* Candidate relational bridge between the two independent FO clones. *)
require import AllCore.
require import R1_FO_Explicit R1_FO_Codec_Adapter
  R1_FO_KEM_Operations R1_FO_Prephase_Envelope.

section.
declare module A <: TwoStageAdv
  {-R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Codec_Adapter.R1_FO.KEMROM.RO.RO,
   -R1OracleKEM}.

equiv cca_same_oracle :
  R1_FO_Explicit.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(A)).main ~
  R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(A)).main :
  ={glob A} ==> ={res}.
proof.
proc.
sim.
qed.

equiv cca_clone_oracles :
  R1_FO_Explicit.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(A)).main ~
  R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA(
    R1_FO_Codec_Adapter.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(A)).main :
  ={glob A} ==> ={res}.
proof.
proc.
sim.
qed.

lemma cca_cross_clone_prob &m :
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(A)).main() @ &m : res] =
  Pr[R1_FO_Codec_Adapter.R1_FO.KEMROM.CCA(
    R1_FO_Codec_Adapter.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(A)).main() @ &m : res].
proof.
by byequiv (: ={glob A} ==> ={res}) => //;
   exact cca_clone_oracles.
qed.

end section.
