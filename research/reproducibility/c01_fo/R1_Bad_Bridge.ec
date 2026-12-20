(* Candidate ghost-erasure bridges to the A-free source prephase games. *)
require import AllCore List.
require import R1_FO_Prephase_Envelope R1_Eager_CCA_Direct
  R1_FO_KEM_Operations R1_Source_Bad R1_Source_Prephase_AFree.

section.
declare module B <: TwoStageAdv
  {-UBState,-BBState,-BadState,-PreState,
   -R1E.FunRO,-R1OracleKEM,-R1_FO_Explicit.R1_FO.KEMROM.CCA,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
   -R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

equiv unblocked_oracle_erasure :
  UnblockedBad(B).O.dec ~ PreState.O.dec :
  ={arg, R1E.FunRO.f} /\
  UBState.sk{1} = PreState.sk{2} /\
  UBState.phase{1} = PreState.phase{2} /\
  (UBState.phase{1} => UBState.cstar{1} = PreState.cstar{2})
  ==>
  ={res, R1E.FunRO.f} /\
  UBState.sk{1} = PreState.sk{2} /\
  UBState.phase{1} = PreState.phase{2} /\
  (UBState.phase{1} => UBState.cstar{1} = PreState.cstar{2}).
proof.
proc.
inline *.
by auto => />; smt().
qed.

equiv blocked_oracle_erasure :
  BlockedBad(B).O.dec ~
    R1_FO_Explicit.R1_FO.KEMROM.CCA(R1E.FunRO,R1OracleKEM,
      PrephaseEnvelope(B)).O.dec :
  ={arg, R1E.FunRO.f} /\
  BBState.sk{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.sk{2} /\
  BBState.cstar{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar{2}
  ==>
  ={res, R1E.FunRO.f} /\
  BBState.sk{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.sk{2} /\
  BBState.cstar{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar{2}.
proof.
proc.
inline *.
by auto => />; smt().
qed.

lemma blocked_erasure &m :
  Pr[BlockedBad(B).main() @ &m : res] =
  Pr[PostBlockedPre(B).main() @ &m : res].
proof.
byequiv => //.
proc.
seq 9 10 : (={glob B, R1E.FunRO.f, pk, k1, b, ck0} /\
  pk{1} = pk2{2} /\ ck0{1}.`1 = c0{2} /\
  (if b{1} then k1{1} else ck0{1}.`2) = k0{2} /\
  BBState.sk{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.sk{2} /\
  BBState.cstar{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar{2}).
- inline *; by auto => />; smt().
wp.
call(: ={R1E.FunRO.f} /\
  BBState.sk{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.sk{2} /\
  BBState.cstar{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar{2}).
+ by proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
wp.
call(: ={R1E.FunRO.f} /\
  BBState.sk{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.sk{2} /\
  BBState.cstar{1} = R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar{2}).
+ by proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
by auto => />; smt().
qed.

lemma unblocked_erasure &m :
  Pr[UnblockedBad(B).main() @ &m : res] =
  Pr[PostUnblockedPre(B).main() @ &m : res].
proof.
byequiv => //.
proc.
seq 9 7 : (={glob B, R1E.FunRO.f, pk, k1, b, ck0} /\
  UBState.sk{1} = PreState.sk{2} /\
  !UBState.phase{1} /\ !PreState.phase{2} /\
  UBState.cstar{1} = Some ck0{1}.`1 /\
  PreState.cstar{2} = None).
- inline *; by auto => />; smt().
wp.
call(: ={R1E.FunRO.f} /\
  UBState.sk{1} = PreState.sk{2} /\
  UBState.phase{1} = PreState.phase{2} /\
  (UBState.phase{1} => UBState.cstar{1} = PreState.cstar{2})).
+ by proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
wp.
call(: ={R1E.FunRO.f} /\
  UBState.sk{1} = PreState.sk{2} /\
  UBState.phase{1} = PreState.phase{2} /\
  (UBState.phase{1} => UBState.cstar{1} = PreState.cstar{2})).
+ by proc; inline *; auto => />; smt().
+ by proc; inline *; auto => />; smt().
by auto => />; smt().
qed.

lemma source_gap_bound &m :
  (forall (H <: R1_FO_Explicit.R1_FO.KEMROM.POracle{-B})
          (O <: R1_FO_Explicit.R1_FO.KEMROM.CCA_ORC{-B}),
    islossless O.dec => islossless H.get =>
    islossless B(H,O).pre /\ islossless B(H,O).post) =>
  `|Pr[FullPre(B).main() @ &m : res] -
    Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
      R1_FO_Explicit.R1_FO.KEMROM.RO.RO,
      R1OracleKEM,PrephaseEnvelope(B)).main() @ &m : res]| <=
    Pr[BlockedBad(B).main() @ &m : BadState.bad].
proof.
move=> B_ll.
have hgap := main_gap B &m B_ll.
have hu := unblocked_erasure &m.
have hb := blocked_erasure &m.
have hs := full_source_gap_identity B &m.
by smt().
qed.
end section.
