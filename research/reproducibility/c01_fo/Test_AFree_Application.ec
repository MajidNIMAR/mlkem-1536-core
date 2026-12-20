require import AllCore R1_FO_Explicit R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_Source_Prephase_AFree.

section.
declare module C <: TwoStageAdv
  {-PreState,
   -R1E.FunRO,-R1OracleKEM,
   -R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma instantiate_source_to_blocked &m :
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(C)).main() @ &m : res] =
  Pr[PostBlockedPre(C).main() @ &m : res].
proof.
by apply (source_to_blocked C &m).
qed.

lemma instantiate_full_post &m :
  Pr[FullPre(C).main() @ &m : res] =
  Pr[PostUnblockedPre(C).main() @ &m : res].
proof.
by apply (full_post_unblocked C &m).
qed.

lemma instantiate_gap &m :
  Pr[FullPre(C).main() @ &m : res] -
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
    R1OracleKEM,PrephaseEnvelope(C)).main() @ &m : res] =
  Pr[PostUnblockedPre(C).main() @ &m : res] -
  Pr[PostBlockedPre(C).main() @ &m : res].
proof.
by apply (full_source_gap_identity C &m).
qed.

end section.
