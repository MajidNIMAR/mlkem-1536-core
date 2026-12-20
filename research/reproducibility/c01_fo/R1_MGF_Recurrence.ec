require import AllCore Distr DList List Finite DistrExtra R1_MGF_Factor.

lemma finite_dmap ['a 'b] (d : 'a distr) (f : 'a -> 'b) :
  is_finite (support d) => is_finite (support (dmap d f)).
proof.
move=> hd.
rewrite /dmap.
apply finite_dlet.
+ exact hd.
move=> x _.
by rewrite /(\o); apply finite_dunit.
qed.

lemma finite_dlist (d : 'a distr) n :
  is_finite (support d) => is_finite (support (dlist d n)).
proof.
move=> hd.
elim/natind: n.
+ move=> n hn.
  by rewrite dlist0 1:/#; apply finite_dunit.
move=> n hn ih.
rewrite dlistS 1:/#.
apply finite_dmap.
by apply finite_dprod.
qed.

lemma finite_dcbd3 : is_finite (support (dcbd 3)).
proof.
rewrite is_finiteE; exists (range (-3) 4).
by rewrite range_uniq /= => x; rewrite mem_range supp_dcbd /#.
qed.

lemma exp_dlist_step (d : int distr) n (z : real) :
  0 <= n => is_finite (support d) => 0%r < z =>
  E (dlist d (n+1)) (fun xs => z ^ (sumz xs)) =
  E d (fun x => z ^ x) *
  E (dlist d n) (fun xs => z ^ (sumz xs)).
proof.
move=> hn hfin hz.
have hfinlist : is_finite (support (dlist d n)).
+ by apply finite_dlist.
have hfinprod : is_finite (support (d `*` dlist d n)).
+ by apply finite_dprod.
rewrite dlistS 1:/#.
rewrite (exp_dmap (d `*` dlist d n)
  (fun (xy : int * int list) => xy.`1 :: xy.`2)
  (fun xs => z ^ (sumz xs))).
+ by apply hasE_finite; apply finite_dmap.
have hfun :
  ((fun xs => z ^ (sumz xs)) \o
    (fun (xy : int * int list) => xy.`1 :: xy.`2)) =
  (fun (xy : int * int list) =>
    z ^ xy.`1 * z ^ (sumz xy.`2)).
+ apply fun_ext => [[a xs]] /=.
  by rewrite /sumz /= RField.exprD; smt().
rewrite hfun.
apply (R1_MGF_Factor.exp_dprod_factor d (dlist d n)
  (fun x => z ^ x) (fun xs => z ^ (sumz xs))).
+ by apply hasE_finite.
+ by apply hasE_finite.
by apply hasE_finite.
qed.

lemma exp_dlist_power (d : int distr) n (z : real) :
  0 <= n => is_finite (support d) => 0%r < z =>
  E (dlist d n) (fun xs => z ^ (sumz xs)) =
  (E d (fun x => z ^ x)) ^ n.
proof.
move=> hn hfin hz.
elim/natind: n hn.
+ move=> n hn0 hn.
  have -> : n = 0 by smt().
  by rewrite dlist0 // exp_dunit /sumz /= !RField.expr0.
move=> n hn0 ih _.
rewrite (exp_dlist_step d n z hn0 hfin hz) ih 1:/#.
rewrite RField.exprS 1:/#.
by rewrite RField.mulrC.
qed.
