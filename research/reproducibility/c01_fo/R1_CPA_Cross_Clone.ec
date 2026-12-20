(* Candidate equality between R1's actual FO CPA game and the hashed PKE
   reduction's CPA game. The reduction's native advantages remain open. *)
require import AllCore R1_Hash_PKE_Clone R1_FO_Codec_Adapter.

equiv kg_cross_clone :
  R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE.kg ~
  R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH.kg :
  true ==> ={res}.
proof.
proc.
rndsem*{2} 0.
rnd.
auto => />.
have -> :
  (fun (r : R1_PKE_Codec_Semantics.randomness) =>
    ((R1_Hash_PKE_Clone.R1Hash.kg r).`1,
     (R1_Hash_PKE_Clone.R1Hash.kg r).`2)) =
  R1_PKE_Codec_Semantics.kg_total.
+ apply fun_ext => r.
  rewrite !R1_Hash_PKE_Clone.r1_kg_eq.
  case (R1_PKE_Codec_Semantics.kg_total r) => pk sk.
  by rewrite /=.
by rewrite /R1_FO_Codec_Adapter.kg_distribution; smt().
qed.

equiv enc_cross_clone :
  R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE.enc ~
  R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH.enc :
  ={arg} ==> ={res}.
proof.
proc.
inline *.
wp.
rnd.
by auto => />; smt(R1_Hash_PKE_Clone.r1_enc_eq).
qed.

equiv dec_cross_clone :
  R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE.dec ~
  R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH.dec :
  ={arg} ==> ={res}.
proof.
proc.
inline *.
by auto => />; smt(R1_Hash_PKE_Clone.r1_dec_eq).
qed.

section.
declare module A <: R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.Adversary
  {-R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,
   -R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH,
   -R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH_PRG}.

equiv cpa_cross_clone :
  R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main ~
  R1_Hash_PKE_Clone.R1Hash.FO_MLKEM.UU.TT.PKE.CPA(
    R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH,A).main :
  ={glob A} ==> ={res}.
proof.
proc.
seq 1 1 : (#pre /\ ={pk,sk});
1: by conseq />; call kg_cross_clone; auto => />.
seq 2 2 : (#pre /\ ={m0,m1,b,glob A});
1: by sim.
seq 1 1 : (#pre /\ ={c,glob A});
1: by call enc_cross_clone; auto => />.
by sim.
qed.

lemma cpa_cross_clone_prob &m :
  Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
    R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main() @ &m : res] =
  Pr[R1_Hash_PKE_Clone.R1Hash.FO_MLKEM.UU.TT.PKE.CPA(
    R1_Hash_PKE_Clone.R1Hash.MLWE_PKE_HASH,A).main() @ &m : res].
proof.
by byequiv (: ={glob A} ==> ={res}) => //;
   exact cpa_cross_clone.
qed.

lemma fo_r1_cpa_four_term_bound &m :
  islossless A.guess => islossless A.choose =>
  `| Pr[R1_FO_Codec_Adapter.R1_FO.UU.TT.PKE.CPA(
       R1_FO_Codec_Adapter.R1_FO.UU.TT.BasePKE,A).main() @ &m : res] -
     1%r / 2%r | <=
  `| Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B1(A)).main(false,false) @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B1(A)).main(false,true) @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B2(A)).main(true,false) @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.MLWE_.MLWE_H(
       R1_Hash_PKE_Clone.R1Hash.B2(A)).main(true,true) @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.PRG_KG.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_KG.PRGr,
       R1_Hash_PKE_Clone.R1Hash.D_KG(A)).main() @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.PRG_KG.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_KG.PRGi,
       R1_Hash_PKE_Clone.R1Hash.D_KG(A)).main() @ &m : res] | +
  `| Pr[R1_Hash_PKE_Clone.R1Hash.PRG_ENC.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_ENC.PRGr,
       R1_Hash_PKE_Clone.R1Hash.D_ENC(A)).main() @ &m : res] -
     Pr[R1_Hash_PKE_Clone.R1Hash.PRG_ENC.IND(
       R1_Hash_PKE_Clone.R1Hash.PRG_ENC.PRGi,
       R1_Hash_PKE_Clone.R1Hash.D_ENC(A)).main() @ &m : res] |.
proof.
move=> hguess hchoose.
rewrite cpa_cross_clone_prob.
exact (R1_Hash_PKE_Clone.R1Hash.main_theorem A &m hguess hchoose).
qed.

end section.
