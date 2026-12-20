require import AllCore Distr DistrExtra RealSeries StdOrder Finite
  R1_MGF_Abstract_3072 R1_MGF_Markov.
import RealOrder.

(* This theorem is about dcorrect_abstract only. The four atomic moment
   equalities and the final rational comparison are explicit premises. *)
lemma abstract_tail_from_atom_moments (z p c bound : real) :
  1%r <= z =>
  E R1_MGF_Abstract_3072.dproduct_cbd3 (fun x => z ^ x) = p =>
  E (dcbd 3) (fun x => z ^ x) = c =>
  E R1_MGF_Abstract_3072.dproduct_cbd3
    (fun x => (1%r / z) ^ x) = p =>
  E (dcbd 3) (fun x => (1%r / z) ^ x) = c =>
  2%r * 256%r * (p ^ 3072 * c) <= bound * z ^ 1800 =>
  256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => x < -1799 \/ 1799 < x) <= bound.
proof.
move=> hz hp hc hpn hcn hnum.
have hzpos : 0%r < z by smt().
have hzin : 0%r < 1%r / z by rewrite divr_gt0; smt().
have hplus :
  E R1_MGF_Abstract_3072.dcorrect_abstract (fun x => z ^ x) =
  p ^ 3072 * c.
+ by rewrite (R1_MGF_Abstract_3072.abstract_correct_mgf z hzpos) hp hc.
have hminus :
  E R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => z ^ (-x)) = p ^ 3072 * c.
+ have hfun : (fun x : int => z ^ (-x)) =
      (fun x : int => (1%r / z) ^ x).
  + apply fun_ext => x /=.
    by rewrite RField.exprV.
  rewrite hfun.
  by rewrite (R1_MGF_Abstract_3072.abstract_correct_mgf
    (1%r / z) hzin) hpn hcn.
have hsumplus :
  sum (fun x => mu1 R1_MGF_Abstract_3072.dcorrect_abstract x * z ^ x) =
  E R1_MGF_Abstract_3072.dcorrect_abstract (fun x => z ^ x).
+ rewrite /E.
  by apply eq_sum => x /=; ring.
have hsumminus :
  sum (fun x => mu1 R1_MGF_Abstract_3072.dcorrect_abstract x * z ^ (-x)) =
  E R1_MGF_Abstract_3072.dcorrect_abstract (fun x => z ^ (-x)).
+ rewrite /E.
  by apply eq_sum => x /=; ring.
have hfinplus :
  summable (fun x => mu1 R1_MGF_Abstract_3072.dcorrect_abstract x * z ^ x).
+ apply: (summable_fin
    (fun x => mu1 R1_MGF_Abstract_3072.dcorrect_abstract x * z ^ x)
    (to_seq (support R1_MGF_Abstract_3072.dcorrect_abstract))).
  move=> x hx.
  rewrite mem_to_seq 1:R1_MGF_Abstract_3072.finite_dcorrect_abstract.
  rewrite supportP.
  by smt().
have hfinminus :
  summable (fun x => mu1 R1_MGF_Abstract_3072.dcorrect_abstract x * z ^ (-x)).
+ apply: (summable_fin
    (fun x => mu1 R1_MGF_Abstract_3072.dcorrect_abstract x * z ^ (-x))
    (to_seq (support R1_MGF_Abstract_3072.dcorrect_abstract))).
  move=> x hx.
  rewrite mem_to_seq 1:R1_MGF_Abstract_3072.finite_dcorrect_abstract.
  rewrite supportP.
  by smt().
have hmarkov := R1_MGF_Markov.two_sided_markov
  R1_MGF_Abstract_3072.dcorrect_abstract z hz hfinplus hfinminus.
rewrite hsumplus hsumminus hplus hminus in hmarkov.
have hpow : 0%r < z ^ 1800 by rewrite expr_gt0; smt().
have hscaled :
  256%r * z ^ 1800 *
    mu R1_MGF_Abstract_3072.dcorrect_abstract
      (fun x => x < -1799 \/ 1799 < x) <=
  2%r * 256%r * (p ^ 3072 * c).
+ have h256 : 0%r <= 256%r by smt().
  have h := RealOrder.ler_wpmul2l 256%r h256 _ _ hmarkov.
  by smt().
have hcombined := ler_trans (2%r * 256%r * (p ^ 3072 * c))
  _ _ hscaled hnum.
have hfactor :
  z ^ 1800 *
    (256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
      (fun x => x < -1799 \/ 1799 < x)) <=
  z ^ 1800 * bound.
+ have heq_left :
    z ^ 1800 *
      (256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
        (fun x => x < -1799 \/ 1799 < x)) =
    256%r * z ^ 1800 *
      mu R1_MGF_Abstract_3072.dcorrect_abstract
        (fun x => x < -1799 \/ 1799 < x) by ring.
  have heq_right : z ^ 1800 * bound = bound * z ^ 1800 by ring.
  by rewrite heq_left heq_right.
have hcancel := RealOrder.ler_pmul2l (z ^ 1800) hpow
  (256%r * mu R1_MGF_Abstract_3072.dcorrect_abstract
    (fun x => x < -1799 \/ 1799 < x)) bound.
by rewrite -hcancel.
qed.
