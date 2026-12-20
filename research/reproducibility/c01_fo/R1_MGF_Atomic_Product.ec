require import AllCore Distr DistrExtra RealSeries Finite List StdBigop
  R1_MGF_Abstract_3072 R1_MGF_Atomic_CBD.
import Bigreal.BRA.

op cbd3_weighted (f : int -> real) =
  (f (-3) + 6%r * f (-2) + 15%r * f (-1) + 20%r * f 0 +
    15%r * f 1 + 6%r * f 2 + f 3) / 64%r.

lemma cbd3_expectation_explicit (f : int -> real) :
  E (dcbd 3) f = cbd3_weighted f.
proof.
rewrite /E (@sumE_fin _ [-3; -2; -1; 0; 1; 2; 3]).
+ by smt().
+ move=> x hx.
  have hs : x \in dcbd 3.
  + rewrite supportP.
    by smt().
  rewrite supp_dcbd in hs.
  have hcase : x = -3 \/ x = -2 \/ x = -1 \/ x = 0 \/
    x = 1 \/ x = 2 \/ x = 3 by smt().
  by smt().
rewrite /cbd3_weighted !big_consT big_nil /= !dcbd1E.
rewrite mcbd_3_3N mcbd_3_2N mcbd_3_1N mcbd_3_0
  mcbd_3_1 mcbd_3_2 mcbd_3_3.
by ring.
qed.

(* Fubini is unconditional here because each CBD(3) support is finite. *)
lemma cbd3_product_nested_expectation (f : int * int -> real) :
  E (dcbd 3 `*` dcbd 3) f =
  E (dcbd 3) (fun a => E (dcbd 3) (fun b => f (a,b))).
proof.
have hfin : is_finite (support (dcbd 3 `*` dcbd 3)).
+ by apply finite_dprod;
    exact R1_MGF_Recurrence.finite_dcbd3.
have hs : hasE (dcbd 3 `*` dcbd 3) f.
+ by apply hasE_finite.
rewrite /E.
rewrite (RealSeries.sum_pair
  (fun ab : int * int => f ab * mu1 (dcbd 3 `*` dcbd 3) ab) hs).
have hinner :
  (fun a => sum (fun b => f (a,b) * mu1 (dcbd 3 `*` dcbd 3) (a,b))) =
  (fun a => mu1 (dcbd 3) a * E (dcbd 3) (fun b => f (a,b))).
+ apply fun_ext => a.
  rewrite /E -sumZ.
  apply eq_sum => b /=.
  by rewrite dprod1E; ring.
rewrite hinner /E.
by apply eq_sum => a /=; ring.
qed.

lemma cbd3_product_moment_nested (z : real) :
  E R1_MGF_Abstract_3072.dproduct_cbd3 (fun x => z ^ x) =
  E (dcbd 3) (fun a => R1_MGF_Atomic_CBD.cbd3_poly (z ^ a)).
proof.
rewrite /R1_MGF_Abstract_3072.dproduct_cbd3 exp_dmap.
+ by apply hasE_finite;
    exact R1_MGF_Abstract_3072.finite_dproduct_cbd3.
rewrite /(\o).
rewrite (cbd3_product_nested_expectation
  (fun (ab : int * int) => z ^ (ab.`1 * ab.`2))).
have hfun :
  (fun a => E (dcbd 3) (fun b => z ^ (a * b))) =
  (fun a => R1_MGF_Atomic_CBD.cbd3_poly (z ^ a)).
+ apply fun_ext => a.
  rewrite -(R1_MGF_Atomic_CBD.cbd3_moment_explicit (z ^ a)).
  rewrite /E.
  by apply eq_sum => b /=; rewrite RField.exprM.
by rewrite hfun.
qed.

lemma cbd3_product_moment_finite (z : real) :
  E R1_MGF_Abstract_3072.dproduct_cbd3 (fun x => z ^ x) =
  cbd3_weighted (fun a => R1_MGF_Atomic_CBD.cbd3_poly (z ^ a)).
proof.
by rewrite cbd3_product_moment_nested cbd3_expectation_explicit.
qed.
