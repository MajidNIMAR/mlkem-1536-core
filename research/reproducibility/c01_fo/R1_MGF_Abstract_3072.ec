require import AllCore Distr DList List Finite DistrExtra
  R1_MGF_Factor R1_MGF_Recurrence.

op dproduct_cbd3 : int distr =
  dmap (dcbd 3 `*` dcbd 3) (fun (xy : int * int) => xy.`1 * xy.`2).

op dsum3072 : int distr =
  dmap (dlist dproduct_cbd3 3072) sumz.

op dcorrect_abstract : int distr =
  dmap (dsum3072 `*` dcbd 3)
    (fun (xy : int * int) => xy.`1 + xy.`2).

lemma finite_dproduct_cbd3 : is_finite (support dproduct_cbd3).
proof.
rewrite /dproduct_cbd3.
apply R1_MGF_Recurrence.finite_dmap.
by apply finite_dprod; exact R1_MGF_Recurrence.finite_dcbd3.
qed.

lemma finite_dsum3072 : is_finite (support dsum3072).
proof.
rewrite /dsum3072.
apply R1_MGF_Recurrence.finite_dmap.
by apply R1_MGF_Recurrence.finite_dlist; exact finite_dproduct_cbd3.
qed.

lemma finite_dcorrect_abstract : is_finite (support dcorrect_abstract).
proof.
rewrite /dcorrect_abstract.
apply R1_MGF_Recurrence.finite_dmap.
by apply finite_dprod; [exact finite_dsum3072 |
  exact R1_MGF_Recurrence.finite_dcbd3].
qed.

lemma abstract_3072_mgf (z : real) :
  0%r < z =>
  E dsum3072 (fun x => z ^ x) =
  (E dproduct_cbd3 (fun x => z ^ x)) ^ 3072.
proof.
move=> hz.
rewrite /dsum3072 exp_dmap.
+ by apply hasE_finite; exact finite_dsum3072.
rewrite /(\o).
by rewrite (R1_MGF_Recurrence.exp_dlist_power
  dproduct_cbd3 3072 z) 1:/# 1:finite_dproduct_cbd3.
qed.

lemma abstract_correct_mgf (z : real) :
  0%r < z =>
  E dcorrect_abstract (fun x => z ^ x) =
  (E dproduct_cbd3 (fun x => z ^ x)) ^ 3072 *
  E (dcbd 3) (fun x => z ^ x).
proof.
move=> hz.
rewrite /dcorrect_abstract.
have hsum := R1_MGF_Factor.exp_sum_independent
  dsum3072 (dcbd 3) z hz _ _ _ _.
+ by apply hasE_finite; exact finite_dsum3072.
+ by apply hasE_finite; exact R1_MGF_Recurrence.finite_dcbd3.
+ by apply hasE_finite; apply finite_dprod;
    [exact finite_dsum3072 | exact R1_MGF_Recurrence.finite_dcbd3].
+ by apply hasE_finite; exact finite_dcorrect_abstract.
rewrite hsum.
by rewrite (abstract_3072_mgf z hz).
qed.
