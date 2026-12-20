(* Private proof attempt: semantic lazy/total-RO coupling for the exact R1 FO game. *)
require import AllCore List FinType.
require import R1_FO_Explicit R1_Enum_Explicit R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope.

clone import FinType.FinProdType as FInput with
  type t1 <- bytes32,
  type t2 <- bytes32,
  op FT1.enum <- R1_Enum_Card.explicit32,
  op FT2.enum <- R1_Enum_Card.explicit32
  proof FT1.enum_spec by apply R1_Enum_Explicit.explicit32_enum_spec
  proof FT2.enum_spec by apply R1_Enum_Explicit.explicit32_enum_spec.

clone import R1_FO.KEMROM.RO.FinEager as R1E with
  op FinFrom.enum = FInput.enum
  proof FinFrom.enum_spec by apply FInput.enum_spec
  proof *.

module (DirectCCA(A : TwoStageAdv) : R1E.FinRO_Distinguisher)
  (G : R1_FO.KEMROM.RO.RO) = {
  proc distinguish(x : unit) : bool = {
    var r : bool;
    r <@ R1_FO.KEMROM.CCA(G,R1OracleKEM,PrephaseEnvelope(A)).main();
    return r;
  }
}.

section.
declare module A <: TwoStageAdv
  {-R1_FO.KEMROM.CCA,-R1_FO.KEMROM.RO.RO,-R1_FO.KEMROM.RO.FRO,
   -R1E.FunRO,-R1OracleKEM}.

lemma cca_double_init_lazy &m :
  Pr[R1_FO.KEMROM.CCA(R1_FO.KEMROM.RO.RO,R1OracleKEM,
    PrephaseEnvelope(A)).main() @ &m : res] =
  Pr[R1_FO.KEMROM.RO.MainD(DirectCCA(A),R1_FO.KEMROM.RO.RO)
    .distinguish() @ &m : res].
proof.
byequiv => //.
proc.
inline {2} 2.
inline {2} 3.
inline {1} 1.
inline {2} 1.
inline {2} 3.
seq 1 3 : (={glob A, R1_FO.KEMROM.RO.RO.m}).
- by auto.
wp.
by sim.
qed.

lemma cca_mainD_eager &m :
  Pr[R1_FO.KEMROM.RO.MainD(DirectCCA(A),R1_FO.KEMROM.RO.RO)
    .distinguish() @ &m : res] =
  Pr[R1_FO.KEMROM.RO.MainD(DirectCCA(A),R1E.FunRO)
    .distinguish() @ &m : res].
proof.
have := R1E.pr_FinRO_FunRO_D _ (DirectCCA(A)) &m () idfun.
- by move=> x; smt(R1_FO_Codec_Adapter.d32_ll Distr.dprod_ll).
have := R1E.pr_RO_FinRO_D _ (DirectCCA(A)) &m () idfun.
- by move=> x; smt(R1_FO_Codec_Adapter.d32_ll Distr.dprod_ll).
by smt().
qed.

lemma cca_lazy_to_total_g &m :
  Pr[R1_FO.KEMROM.CCA(R1_FO.KEMROM.RO.RO,R1OracleKEM,
    PrephaseEnvelope(A)).main() @ &m : res] =
  Pr[R1_FO.KEMROM.RO.MainD(DirectCCA(A),R1E.FunRO)
    .distinguish() @ &m : res].
proof.
by rewrite cca_double_init_lazy cca_mainD_eager.
qed.
end section.
