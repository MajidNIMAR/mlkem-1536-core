(* Semantic replacement of the FO_TT.B.find fallback by a bounded prefix.
   This is independent of the choice of finite enumeration order. *)
require import AllCore List.

lemma first_missing_in_prefix ['a]
  (universe queried : 'a list) (n : int) :
  0 <= n => n + 1 <= size universe =>
  size queried <= n => uniq universe => uniq queried =>
  0 < size (filter (fun x => !x \in queried) (take (n + 1) universe)).
proof.
move => n0 nsize qsize uniu uniq.
pose prefix := take (n + 1) universe.
have prefix_size : size prefix = n + 1.
+ by rewrite /prefix size_take; smt().
have prefix_uniq : uniq prefix.
+ by rewrite /prefix; apply uniq_take.
have count_le : count (mem queried) prefix <= size queried.
+ rewrite (count_swap _ _ uniq prefix_uniq).
  by smt(count_size).
have partition :
  count (mem queried) prefix +
  count (fun x => !x \in queried) prefix = size prefix.
+ by have := count_predC (mem queried) prefix; rewrite /predC /=.
rewrite size_filter.
by smt().
qed.

lemma bounded_first_missing ['a]
  (universe queried : 'a list) (n : int) :
  0 <= n => n + 1 <= size universe =>
  size queried <= n => uniq universe => uniq queried =>
  head witness (filter (fun x => !x \in queried) universe) =
  head witness (filter (fun x => !x \in queried) (take (n + 1) universe)).
proof.
move => n0 nsize qsize uniu uniq.
have has_first :
  0 < size (filter (fun x => !x \in queried) (take (n + 1) universe)).
+ by apply first_missing_in_prefix.
rewrite -{1}(cat_take_drop (n + 1) universe) filter_cat.
case: (filter (fun x => !x \in queried) (take (n + 1) universe)) has_first
  => [|x0 rest] //=.
qed.
