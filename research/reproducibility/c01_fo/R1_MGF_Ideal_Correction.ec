require import AllCore Distr DistrExtra StdOrder
  R1_MGF_Byte25_Prob R1_MGF_Byte25_Event R1_MGF_Five_Law
  R1_MGF_Abstract_3072 R1_MGF_Symmetric_Moment R1_MGF_Atomic_CBD
  R1_Byte_Bad_Union R1_CBD_Bad_Five_Draw_Law
  R1_CBD_Bad_Probability R1_Ideal_N_Bad_Law.
from JazzEC require import Array256.
import RealOrder.

op outside_int (x : int) : bool = x < -1799 \/ 1799 < x.

lemma byte_coefficient_abstract &m (j : int) (E : int -> bool) :
  0 <= j < 256 =>
  Pr[R1_Byte_Bad_Union.ByteSignedArray.main() @ &m : E res.[j]] =
  mu R1_MGF_Abstract_3072.dcorrect_abstract E.
proof.
move=> hj.
rewrite (R1_MGF_Byte25_Event.signed_coefficient_event_prob &m j E hj).
have hdef :
  dmap R1_MGF_Byte25_Prob.dcoeff_five
    (fun v => R1_MGF_Byte25_Prob.coeff_noise_five v j) =
  dmap R1_MGF_Five_Law.dcoeff_five
    (R1_MGF_Five_Law.noise_five j).
+ by rewrite /R1_MGF_Byte25_Prob.dcoeff_five
    /R1_MGF_Byte25_Prob.dcoeff_quad
    /R1_MGF_Byte25_Prob.coeff_noise_five
    /R1_MGF_Five_Law.dcoeff_five
    /R1_MGF_Five_Law.dcoeff_quad
    /R1_MGF_Five_Law.noise_five.
by rewrite hdef (R1_MGF_Five_Law.noise_five_abstract j hj).
qed.

lemma byte_signed_union_abstract &m :
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res] <=
  256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract outside_int.
proof.
apply (R1_Byte_Bad_Union.byte_bad_signed_union &m
  (mu R1_MGF_Abstract_3072.dcorrect_abstract outside_int)).
move=> j hj.
rewrite /R1_Byte_Bad_Union.outside.
have heq := byte_coefficient_abstract &m j outside_int hj.
by rewrite heq.
qed.

lemma byte_signed_from_finite_moment_bound &m (z bound : real) :
  1%r <= z =>
  2%r * 256%r *
    (R1_MGF_Symmetric_Moment.product_moment_expr z ^ 3072 *
      R1_MGF_Atomic_CBD.cbd3_poly z) <=
    bound * z ^ 1800 =>
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res] <= bound.
proof.
move=> hz hnum.
have hbyte := byte_signed_union_abstract &m.
have htail := R1_MGF_Symmetric_Moment.abstract_tail_from_finite_moment_bound
  z bound hz hnum.
rewrite /outside_int in hbyte.
by smt().
qed.

lemma ideal_bad_eta_from_finite_moment_bound &m (z bound : real) :
  1%r <= z =>
  2%r * 256%r *
    (R1_MGF_Symmetric_Moment.product_moment_expr z ^ 3072 *
      R1_MGF_Atomic_CBD.cbd3_poly z) <=
    bound * z ^ 1800 =>
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <= bound.
proof.
move=> hz hnum.
have hbad := R1_CBD_Bad_Five_Draw_Law.badalone_le_signed &m.
have hbyte := byte_signed_from_finite_moment_bound &m z bound hz hnum.
by smt().
qed.
