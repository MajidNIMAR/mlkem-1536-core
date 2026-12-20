require import AllCore StdOrder R1_MGF_Atomic_CBD R1_MGF_Atomic_Product
  R1_MGF_Symmetric_Moment.
import RealOrder.

op tilt : real = 13%r / 10%r.
op cbd_moment : real = 148035889%r / 140608000%r.
op product_moment : real =
  23567244337486687277129%r / 21718014715904000000000%r.
op product_upper : real = 543%r / 500%r.
op cbd_upper : real = 1053%r / 1000%r.
op shrink : real = 55%r / 128%r.
op dyadic300 : real = (1%r / 64%r) ^ 50.

lemma real_cube (x : real) : x ^ 3 = x * x * x.
proof.
by rewrite (RField.exprS x 2) 1:/# RField.expr2; ring.
qed.

lemma real_four (x : real) : x ^ 4 = (x * x) * (x * x).
proof.
by rewrite (_: 4 = 2 * 2) 1:/# RField.exprM !RField.expr2.
qed.

lemma real_six (x : real) :
  x ^ 6 = (x * x * x) * (x * x * x).
proof.
by rewrite (_: 6 = 3 * 2) 1:/# RField.exprM RField.expr2 real_cube.
qed.

lemma real_nine (x : real) :
  x ^ 9 = (x * x * x) * (x * x * x) * (x * x * x).
proof.
by rewrite (_: 9 = 3 * 3) 1:/# RField.exprM !real_cube.
qed.

lemma real_five (x : real) : x ^ 5 = (x * x) * (x * x) * x.
proof.
by rewrite (_: 5 = 4 + 1) 1:/# RField.exprD_nneg 1:/# 1:/#
  real_four RField.expr1.
qed.

lemma real_seven (x : real) :
  x ^ 7 = (x * x) * (x * x) * (x * x * x).
proof.
by rewrite (_: 7 = 4 + 3) 1:/# RField.exprD_nneg 1:/# 1:/#
  real_four real_cube.
qed.

lemma real_eight (x : real) :
  x ^ 8 = ((x * x) * (x * x)) * ((x * x) * (x * x)).
proof.
by rewrite (_: 8 = 4 * 2) 1:/# RField.exprM RField.expr2
  real_four.
qed.

lemma real_twelve (x : real) :
  x ^ 12 = ((x * x * x) * (x * x * x)) *
    ((x * x * x) * (x * x * x)).
proof.
by rewrite (_: 12 = 3 * 4) 1:/# RField.exprM real_four
  real_cube.
qed.

lemma cbd3_numeric :
  R1_MGF_Atomic_CBD.cbd3_poly tilt = cbd_moment.
proof.
rewrite /R1_MGF_Atomic_CBD.cbd3_poly /tilt /cbd_moment.
rewrite !RField.exprN !real_cube !RField.expr2 !RField.expr1.
field; smt().
qed.

lemma product_numeric :
  R1_MGF_Symmetric_Moment.product_moment_expr tilt = product_moment.
proof.
rewrite /R1_MGF_Symmetric_Moment.product_moment_expr
  /R1_MGF_Atomic_Product.cbd3_weighted
  /R1_MGF_Atomic_CBD.cbd3_poly
  /tilt /product_moment.
rewrite -!RField.exprM /=.
rewrite !RField.exprN !real_nine !real_six !real_four
  !real_cube !RField.expr2 !RField.expr1 !RField.expr0.
field; smt().
qed.

lemma abstract_tail_numeric_moments (bound : real) :
  2%r * 256%r * (product_moment ^ 3072 * cbd_moment) <=
    bound * tilt ^ 1800 =>
  256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => x < -1799 \/ 1799 < x) <= bound.
proof.
move=> hnum.
apply (R1_MGF_Symmetric_Moment.abstract_tail_from_finite_moment_bound
  tilt bound).
+ by rewrite /tilt; smt().
by rewrite product_numeric cbd3_numeric.
qed.

lemma product_upper_bound : product_moment < product_upper.
proof.
by rewrite /product_moment /product_upper; smt().
qed.

lemma cbd_upper_bound : cbd_moment < cbd_upper.
proof.
by rewrite /cbd_moment /cbd_upper; smt().
qed.

lemma block_ratio_bound :
  product_upper ^ 12 < tilt ^ 7 * shrink.
proof.
rewrite /product_upper /tilt /shrink real_twelve real_seven.
by smt().
qed.

lemma shrink_fifth_bound : shrink ^ 5 < 1%r / 64%r.
proof.
rewrite /shrink real_five.
by smt().
qed.

lemma end_block_bound :
  8%r * cbd_upper * shrink < tilt ^ 8.
proof.
rewrite /cbd_upper /shrink /tilt real_eight.
by smt().
qed.

lemma product_power_bound :
  product_moment ^ 3072 <= tilt ^ 1792 * shrink ^ 256.
proof.
have hp : product_moment ^ 3072 <= product_upper ^ 3072.
+ apply (ler_pexp 3072 product_moment product_upper); first by smt().
  split; first by rewrite /product_moment; smt().
  by smt(product_upper_bound).
have hb : (product_upper ^ 12) ^ 256 <=
    (tilt ^ 7 * shrink) ^ 256.
+ apply (ler_pexp 256 (product_upper ^ 12)
    (tilt ^ 7 * shrink)); first by smt().
  split; first by apply expr_ge0; rewrite /product_upper; smt().
  by smt(block_ratio_bound).
rewrite -(RField.exprM product_upper 12 256)
  (RField.exprMn (tilt ^ 7) shrink 256) 1:/#
  -(RField.exprM tilt 7 256) in hb.
have hb' : product_upper ^ 3072 <= tilt ^ 1792 * shrink ^ 256.
+ move: hb; rewrite (_: 12 * 256 = 3072) 1:/#
    (_: 7 * 256 = 1792) 1:/#.
  by [].
by smt().
qed.

lemma shrink_power_bound :
  shrink ^ 256 <= shrink * (1%r / 64%r) ^ 51.
proof.
have hpos : 0%r <= shrink by rewrite /shrink; smt().
have hbase : 0%r <= shrink ^ 5 by apply expr_ge0.
have hb : (shrink ^ 5) ^ 51 <= (1%r / 64%r) ^ 51.
+ apply (ler_pexp 51 (shrink ^ 5) (1%r / 64%r)); first by smt().
  split; first exact hbase.
  by smt(shrink_fifth_bound).
rewrite -(RField.exprM shrink 5 51)
  (_: 5 * 51 = 255) 1:/# in hb.
have hm := ler_wpmul2r shrink hpos
  (shrink ^ 255) ((1%r / 64%r) ^ 51) hb.
have hpow : shrink ^ 256 = shrink ^ 255 * shrink.
+ by rewrite (_: 256 = 255 + 1) 1:/# RField.exprD_nneg
    1:/# 1:/# RField.expr1.
have hcomm : shrink * (1%r / 64%r) ^ 51 =
  (1%r / 64%r) ^ 51 * shrink by ring.
rewrite hpow hcomm.
exact hm.
qed.

lemma numeric_dyadic300 :
  2%r * 256%r * (product_moment ^ 3072 * cbd_moment) <=
  dyadic300 * tilt ^ 1800.
proof.
have hp0 : 0%r <= product_moment ^ 3072.
+ apply expr_ge0; rewrite /product_moment; smt().
have hc0 : 0%r <= cbd_moment by rewrite /cbd_moment; smt().
have hcup : 0%r <= cbd_upper by rewrite /cbd_upper; smt().
have hz0 : 0%r <= tilt ^ 1792.
+ apply expr_ge0; rewrite /tilt; smt().
have hd0 : 0%r <= dyadic300.
+ rewrite /dyadic300; apply expr_ge0; smt().
have hprod0 : product_moment ^ 3072 * cbd_moment <=
  (tilt ^ 1792 * shrink ^ 256) * cbd_upper.
+ apply (ler_pmul (product_moment ^ 3072)
    (tilt ^ 1792 * shrink ^ 256) cbd_moment cbd_upper).
  + exact hp0.
  + exact hc0.
  + exact product_power_bound.
  + by smt(cbd_upper_bound).
have hprod :
  512%r * (product_moment ^ 3072 * cbd_moment) <=
  512%r * ((tilt ^ 1792 * shrink ^ 256) * cbd_upper).
+ exact (ler_wpmul2l 512%r _ _ _ hprod0).
have hscale0 : 0%r <= 512%r * tilt ^ 1792 * cbd_upper
  by smt(mulr_ge0).
have hshrink0 := ler_wpmul2l
  (512%r * tilt ^ 1792 * cbd_upper) hscale0
  (shrink ^ 256) (shrink * (1%r / 64%r) ^ 51)
  shrink_power_bound.
have hshrink :
  512%r * ((tilt ^ 1792 * shrink ^ 256) * cbd_upper) <=
  512%r * ((tilt ^ 1792 *
    (shrink * (1%r / 64%r) ^ 51)) * cbd_upper).
+ have hleft :
    512%r * ((tilt ^ 1792 * shrink ^ 256) * cbd_upper) =
    (512%r * tilt ^ 1792 * cbd_upper) * shrink ^ 256 by ring.
  have hright :
    512%r * ((tilt ^ 1792 *
      (shrink * (1%r / 64%r) ^ 51)) * cbd_upper) =
    (512%r * tilt ^ 1792 * cbd_upper) *
      (shrink * (1%r / 64%r) ^ 51) by ring.
  by rewrite hleft hright.
have hcut : (1%r / 64%r) ^ 51 =
    dyadic300 * (1%r / 64%r).
+ by rewrite /dyadic300 (_: 51 = 50 + 1) 1:/#
    RField.exprSr 1:/#.
have hnum : 512%r * (1%r / 64%r) = 8%r
  by field; smt().
have hscale_pos : 0%r <= tilt ^ 1792 * dyadic300
  by apply mulr_ge0.
have hend : 8%r * cbd_upper * shrink <= tilt ^ 8
  by smt(end_block_bound).
have hlast0 := ler_wpmul2l
  (tilt ^ 1792 * dyadic300) hscale_pos
  (8%r * cbd_upper * shrink) (tilt ^ 8) hend.
have hlastleft :
  512%r * ((tilt ^ 1792 *
    (shrink * (1%r / 64%r) ^ 51)) * cbd_upper) =
  (tilt ^ 1792 * dyadic300) *
    (8%r * cbd_upper * shrink).
+ rewrite hcut -hnum.
  by ring.
have hlastrest :
  (tilt ^ 1792 * dyadic300) * tilt ^ 8 =
  dyadic300 * tilt ^ 1800.
+ rewrite (_: 1800 = 1792 + 8) 1:/# RField.exprD_nneg
    1:/# 1:/#.
  by ring.
have hlast :
  512%r * ((tilt ^ 1792 *
    (shrink * (1%r / 64%r) ^ 51)) * cbd_upper) <=
  dyadic300 * tilt ^ 1800.
+ by rewrite hlastleft -hlastrest.
have hcombined := ler_trans _ _ _ hprod hshrink.
have hcombined2 := ler_trans _ _ _ hcombined hlast.
have h512 : 2%r * 256%r = 512%r by ring.
rewrite h512.
exact hcombined2.
qed.

lemma dyadic300_as_pow2 : dyadic300 = (1%r / 2%r) ^ 300.
proof.
have h6 : 1%r / 64%r = (1%r / 2%r) ^ 6.
+ rewrite real_six.
  by field; smt().
rewrite /dyadic300 h6
  -(RField.exprM (1%r / 2%r) 6 50)
  (_: 6 * 50 = 300) 1:/#.
by [].
qed.

lemma abstract_tail_dyadic300 :
  256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => x < -1799 \/ 1799 < x) <=
  (1%r / 2%r) ^ 300.
proof.
rewrite -dyadic300_as_pow2.
apply (abstract_tail_numeric_moments dyadic300).
exact numeric_dyadic300.
qed.

