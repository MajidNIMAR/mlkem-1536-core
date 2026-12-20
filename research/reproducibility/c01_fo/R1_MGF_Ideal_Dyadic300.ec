require import AllCore
  R1_MGF_Rational_Internal R1_MGF_Ideal_Correction
  R1_CBD_Bad_Five_Draw_Law R1_CBD_Bad_Probability
  R1_Ideal_N_Bad_Law.

lemma byte_signed_dyadic300 &m :
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res] <=
  (1%r / 2%r) ^ 300.
proof.
have hbyte := R1_MGF_Ideal_Correction.byte_signed_union_abstract &m.
have hnum := R1_MGF_Rational_Internal.abstract_tail_dyadic300.
rewrite /R1_MGF_Ideal_Correction.outside_int in hbyte.
by smt().
qed.

lemma ideal_bad_dyadic300 &m :
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <=
  (1%r / 2%r) ^ 300.
proof.
have hbad := R1_CBD_Bad_Five_Draw_Law.badalone_le_signed &m.
have hbyte := byte_signed_dyadic300 &m.
by smt().
qed.
