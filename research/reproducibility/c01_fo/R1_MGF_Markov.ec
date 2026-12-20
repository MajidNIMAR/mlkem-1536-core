require import AllCore Distr RealSeries StdOrder.
import RealOrder.

(* Generic Markov bridge for a discrete signed coefficient.  The bound on
   its moment and the law of the concrete coefficient remain separate. *)
lemma discrete_markov (d : int distr) (f : int -> real)
  (bad : int -> bool) (threshold : real) :
  0%r <= threshold =>
  (forall x, 0%r <= f x) =>
  (forall x, bad x => threshold <= f x) =>
  summable (fun x => mu1 d x * f x) =>
  threshold * mu d bad <= sum (fun x => mu1 d x * f x).
proof.
move=> hthreshold hnonneg hbad hs.
rewrite muE -RealSeries.sumZ.
apply RealSeries.ler_sum_pos.
+ move=> x /=; split.
  + by case: (bad x) => /=; smt(ge0_mu).
  case: (bad x) => bx /=.
  + have hmu : 0%r <= mu1 d x by rewrite ge0_mu.
    have hf := hbad x bx.
    by smt().
  + have hmu : 0%r <= mu1 d x by rewrite ge0_mu.
    have hf := hnonneg x.
    by smt().
exact hs.
qed.

lemma positive_tail_markov (d : int distr) (z : real) :
  1%r <= z =>
  summable (fun x => mu1 d x * z ^ x) =>
  z ^ 1800 * mu d (fun x => 1800 <= x) <=
  sum (fun x => mu1 d x * z ^ x).
proof.
move=> hz hs.
apply (discrete_markov d (fun x => z ^ x)
  (fun x => 1800 <= x) (z ^ 1800)).
+ by rewrite expr_ge0; smt().
+ by move=> x; rewrite expr_ge0; smt().
+ move=> x hx.
  by apply RealOrder.ler_weexpn2l; smt().
exact hs.
qed.

lemma negative_tail_markov (d : int distr) (z : real) :
  1%r <= z =>
  summable (fun x => mu1 d x * z ^ (-x)) =>
  z ^ 1800 * mu d (fun x => x <= -1800) <=
  sum (fun x => mu1 d x * z ^ (-x)).
proof.
move=> hz hs.
apply (discrete_markov d (fun x => z ^ (-x))
  (fun x => x <= -1800) (z ^ 1800)).
+ by rewrite expr_ge0; smt().
+ by move=> x; rewrite expr_ge0; smt().
+ move=> x hx.
  by apply RealOrder.ler_weexpn2l; smt().
exact hs.
qed.
lemma two_sided_markov (d : int distr) (z : real) :
  1%r <= z =>
  summable (fun x => mu1 d x * z ^ x) =>
  summable (fun x => mu1 d x * z ^ (-x)) =>
  z ^ 1800 * mu d (fun x => x < -1799 \/ 1799 < x) <=
    sum (fun x => mu1 d x * z ^ x) +
    sum (fun x => mu1 d x * z ^ (-x)).
proof.
move=> hz hplus hminus.
have hp := positive_tail_markov d z hz hplus.
have hm := negative_tail_markov d z hz hminus.
have hevent :
  mu d (fun x => x < -1799 \/ 1799 < x) =
  mu d (fun x => x <= -1800 \/ 1800 <= x).
+ apply mu_eq => x /=.
  by rewrite (_: -1799 = -1800 + 1) 1:/# ltzS ltzE /=.
rewrite hevent.
have hunion :
  mu d (fun x => x <= -1800 \/ 1800 <= x) <=
  mu d (fun x => x <= -1800) + mu d (fun x => 1800 <= x).
+ by rewrite mu_or ler_subl_addr ler_addl ge0_mu.
have hpow : 0%r < z ^ 1800 by rewrite expr_gt0; smt().
have hscaled :
  z ^ 1800 * mu d (fun x => x <= -1800 \/ 1800 <= x) <=
  z ^ 1800 *
    (mu d (fun x => x <= -1800) + mu d (fun x => 1800 <= x)).
+ apply RealOrder.ler_pmul2l.
  + exact hpow.
  exact hunion.
have hexpand :
  z ^ 1800 *
    (mu d (fun x => x <= -1800) + mu d (fun x => 1800 <= x)) =
  z ^ 1800 * mu d (fun x => x <= -1800) +
  z ^ 1800 * mu d (fun x => 1800 <= x).
+ by ring.
have hstep :
  z ^ 1800 *
    (mu d (fun x => x <= -1800) + mu d (fun x => 1800 <= x)) <=
  z ^ 1800 * mu d (fun x => x <= -1800) +
  z ^ 1800 * mu d (fun x => 1800 <= x).
+ rewrite ler_eqVlt.
  by left; exact hexpand.
have hsum :
  z ^ 1800 * mu d (fun x => x <= -1800) +
  z ^ 1800 * mu d (fun x => 1800 <= x) <=
  sum (fun x => mu1 d x * z ^ x) +
  sum (fun x => mu1 d x * z ^ (-x)).
+ rewrite (RField.addrC
    (sum (fun x => mu1 d x * z ^ x))
    (sum (fun x => mu1 d x * z ^ (-x)))).
  by apply ler_add; [exact hm | exact hp].
apply (ler_trans (z ^ 1800 *
  (mu d (fun x => x <= -1800) + mu d (fun x => 1800 <= x)))).
+ exact hscaled.
apply (ler_trans (z ^ 1800 * mu d (fun x => x <= -1800) +
  z ^ 1800 * mu d (fun x => 1800 <= x))).
+ exact hstep.
exact hsum.
qed.

lemma two_sided_moment_cap (d : int distr) (z cap : real) :
  1%r <= z =>
  summable (fun x => mu1 d x * z ^ x) =>
  summable (fun x => mu1 d x * z ^ (-x)) =>
  sum (fun x => mu1 d x * z ^ x) <= cap =>
  sum (fun x => mu1 d x * z ^ (-x)) <= cap =>
  z ^ 1800 * mu d (fun x => x < -1799 \/ 1799 < x) <= 2%r * cap.
proof.
move=> hz hplus hminus hcap_plus hcap_minus.
have htail := two_sided_markov d z hz hplus hminus.
have hcap :
  sum (fun x => mu1 d x * z ^ x) +
  sum (fun x => mu1 d x * z ^ (-x)) <= cap + cap.
+ by apply ler_add; [exact hcap_plus | exact hcap_minus].
apply (ler_trans (sum (fun x => mu1 d x * z ^ x) +
  sum (fun x => mu1 d x * z ^ (-x)))).
+ exact htail.
apply (ler_trans (cap + cap)).
+ exact hcap.
rewrite ler_eqVlt.
by left; ring.
qed.

