require import AllCore Distr RealSeries.

lemma exp_dprod_factor ['a 'b]
  (da : 'a distr) (db : 'b distr)
  (fa : 'a -> real) (fb : 'b -> real) :
  hasE da fa => hasE db fb =>
  hasE (da `*` db) (fun (ab : 'a * 'b) => fa ab.`1 * fb ab.`2) =>
  E (da `*` db) (fun (ab : 'a * 'b) => fa ab.`1 * fb ab.`2) =
  E da fa * E db fb.
proof.
move=> ha hb hs.
rewrite /E.
rewrite (sum_pair
  (fun ab : 'a * 'b => (fa ab.`1 * fb ab.`2) * mu1 (da `*` db) ab) hs).
have hfun :
  (fun a => sum (fun b => (fa a * fb b) * mu1 (da `*` db) (a,b))) =
  (fun a => (fa a * mu1 da a) *
    sum (fun b => fb b * mu1 db b)).
+ apply fun_ext => a.
  rewrite -sumZ.
  apply eq_sum => b /=.
  by rewrite dprod1E; ring.
rewrite hfun sumZr.
by rewrite /E.
qed.

lemma exp_sum_independent
  (da db : int distr) (z : real) :
  0%r < z =>
  hasE da (fun x => z ^ x) =>
  hasE db (fun x => z ^ x) =>
  hasE (da `*` db)
    (fun (ab : int * int) => z ^ ab.`1 * z ^ ab.`2) =>
  hasE (dmap (da `*` db)
    (fun (ab : int * int) => ab.`1 + ab.`2))
    (fun x => z ^ x) =>
  E (dmap (da `*` db)
    (fun (ab : int * int) => ab.`1 + ab.`2))
    (fun x => z ^ x) =
  E da (fun x => z ^ x) * E db (fun x => z ^ x).
proof.
move=> hz ha hb hp hsum.
rewrite exp_dmap 1:hsum.
have hfun :
  ((fun x => z ^ x) \o
    (fun (ab : int * int) => ab.`1 + ab.`2)) =
  (fun (ab : int * int) => z ^ ab.`1 * z ^ ab.`2).
+ apply fun_ext => [[a b]] /=.
  by rewrite RField.exprD; smt().
rewrite hfun.
exact (exp_dprod_factor da db (fun x => z ^ x)
  (fun x => z ^ x) ha hb hp).
qed.
