require import AllCore Distr DistrExtra RealSeries
  R1_MGF_Sign R1_MGF_Product_Sign R1_MGF_Abstract_3072
  R1_MGF_Recurrence R1_MGF_Rational_Tail
  R1_MGF_Atomic_CBD R1_MGF_Atomic_Product.

lemma cbd3_inverse_moment (z : real) :
  E (dcbd 3) (fun x => (1%r / z) ^ x) =
  E (dcbd 3) (fun x => z ^ x).
proof.
have hfun : (fun x : int => (1%r / z) ^ x) =
    (fun x : int => z ^ (-x)).
+ apply fun_ext => x /=.
  by rewrite RField.exprV.
rewrite hfun.
have hmap :
  E (dmap (dcbd 3) (fun (x : int) => -x)) (fun x => z ^ x) =
  E (dcbd 3) (fun x => z ^ (-x)).
+ rewrite exp_dmap.
  + apply hasE_finite.
    by rewrite R1_MGF_Sign.cbd3_neg_distribution;
      exact R1_MGF_Recurrence.finite_dcbd3.
  + by rewrite /(\o).
rewrite R1_MGF_Sign.cbd3_neg_distribution in hmap.
by rewrite -hmap.
qed.

lemma cbd3_product_inverse_moment (z : real) :
  E R1_MGF_Abstract_3072.dproduct_cbd3
    (fun x => (1%r / z) ^ x) =
  E R1_MGF_Abstract_3072.dproduct_cbd3 (fun x => z ^ x).
proof.
have hfun : (fun x : int => (1%r / z) ^ x) =
    (fun x : int => z ^ (-x)).
+ apply fun_ext => x /=.
  by rewrite RField.exprV.
rewrite hfun.
have hmap :
  E (dmap R1_MGF_Abstract_3072.dproduct_cbd3
      (fun (x : int) => -x)) (fun x => z ^ x) =
  E R1_MGF_Abstract_3072.dproduct_cbd3
      (fun x => z ^ (-x)).
+ rewrite exp_dmap.
  + apply hasE_finite.
    by rewrite R1_MGF_Product_Sign.cbd3_product_symmetric;
      exact R1_MGF_Abstract_3072.finite_dproduct_cbd3.
  + by rewrite /(\o).
rewrite R1_MGF_Product_Sign.cbd3_product_symmetric in hmap.
by rewrite -hmap.
qed.

lemma abstract_tail_from_two_atom_moments (z p c bound : real) :
  1%r <= z =>
  E R1_MGF_Abstract_3072.dproduct_cbd3 (fun x => z ^ x) = p =>
  E (dcbd 3) (fun x => z ^ x) = c =>
  2%r * 256%r * (p ^ 3072 * c) <= bound * z ^ 1800 =>
  256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => x < -1799 \/ 1799 < x) <= bound.
proof.
move=> hz hp hc hnum.
apply (R1_MGF_Rational_Tail.abstract_tail_from_atom_moments
  z p c bound).
+ exact hz.
+ exact hp.
+ exact hc.
+ by rewrite cbd3_product_inverse_moment hp.
+ by rewrite cbd3_inverse_moment hc.
+ exact hnum.
qed.

op product_moment_expr (z : real) =
  R1_MGF_Atomic_Product.cbd3_weighted
    (fun a => R1_MGF_Atomic_CBD.cbd3_poly (z ^ a)).

lemma abstract_tail_from_finite_moment_bound (z bound : real) :
  1%r <= z =>
  2%r * 256%r *
    (product_moment_expr z ^ 3072 * R1_MGF_Atomic_CBD.cbd3_poly z) <=
    bound * z ^ 1800 =>
  256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => x < -1799 \/ 1799 < x) <= bound.
proof.
move=> hz hnum.
apply (abstract_tail_from_two_atom_moments
  z (product_moment_expr z) (R1_MGF_Atomic_CBD.cbd3_poly z) bound).
+ exact hz.
+ by rewrite /product_moment_expr
    R1_MGF_Atomic_Product.cbd3_product_moment_finite.
+ by rewrite R1_MGF_Atomic_CBD.cbd3_moment_explicit.
+ exact hnum.
qed.
