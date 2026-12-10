require import AllCore List IntDiv StdOrder.
import IntOrder.
from Jasmin require import JWord.
from JazzEC require import Array32.
require import R1_Enum_Card R1_Enum_Explicit.

lemma nth_allpairs_block ['a 'b 'c]
  (f : 'a -> 'b -> 'c) (xs : 'a list) (ys : 'b list)
  (xa : 'a) (xb : 'b) (xc : 'c) (i : int) :
  0 <= i < size xs * size ys => 0 < size ys =>
  nth xc (allpairs f xs ys) i =
    f (nth xa xs (i %/ size ys)) (nth xb ys (i %% size ys)).
proof.
elim: xs i => [|x xs ih] i /=.
+ by smt().
move=> hi hy.
rewrite allpairs_consl.
case: (i < size ys) => hfirst.
+ rewrite nth_cat size_map.
  by smt(nth_map divz_small modz_small).
rewrite nth_cat size_map.
have hrest : 0 <= i - size ys < size xs * size ys by smt().
rewrite (ih (i - size ys)) 1,2:/#.
have htmp : (1 * size ys + (i - size ys)) %/ size ys =
            1 + (i - size ys) %/ size ys
  by rewrite divzMDl 1:/#.
have hdiv : i %/ size ys = (i - size ys) %/ size ys + 1
  by smt().
have hmtmp : (1 * size ys + (i - size ys)) %% size ys =
             (i - size ys) %% size ys
  by rewrite modzMDl.
have hmod : i %% size ys = (i - size ys) %% size ys
  by smt().
rewrite hdiv hmod.
by smt(nth_behead).
qed.

lemma nth_alltuples_step (n i : int) :
  0 <= n => 0 <= i < W8.modulus ^ (n + 1) =>
  nth [] (alltuples (n + 1) W8.all_words) i =
    nth W8.zero W8.all_words (i %/ W8.modulus ^ n) ::
    nth [] (alltuples n W8.all_words) (i %% W8.modulus ^ n).
proof.
move=> hn hi.
rewrite alltuplesS 1:/#.
have hs : size W8.all_words = W8.modulus
  by rewrite /W8.all_words size_map size_iota /=.
have htuples : size (alltuples n W8.all_words) = W8.modulus ^ n
  by rewrite size_alltuples hs; smt().
have hpow : W8.modulus ^ (n + 1) = W8.modulus * W8.modulus ^ n
  by rewrite exprS 1:/#.
have hbound : 0 <= i < size W8.all_words * size (alltuples n W8.all_words)
  by rewrite hs htuples -hpow.
have hpositive : 0 < size (alltuples n W8.all_words)
  by rewrite htuples; smt(expr_gt0).
rewrite (nth_allpairs_block (::) W8.all_words
  (alltuples n W8.all_words) W8.zero [] [] i) 1:hbound 1:hpositive.
by rewrite htuples.
qed.

lemma nth_w8_all_words (j : int) :
  0 <= j < W8.modulus =>
  nth W8.zero W8.all_words j = W8.of_int j.
proof.
move=> hj.
rewrite /W8.all_words.
have hsize : size (iota_ 0 W8.modulus) = W8.modulus
  by rewrite size_iota; smt().
rewrite (nth_map 0 W8.zero W8.of_int j (iota_ 0 W8.modulus)).
+ by rewrite hsize.
rewrite nth_iota.
+ by exact hj.
by [].
qed.

(* A 32-step unranking program. Its state includes the index and a 32-byte accumulator. *)
op index_step (s : int * int * W8.t list) =
  (s.`1 - 1,
   s.`2 %% W8.modulus ^ (s.`1 - 1),
   s.`3 ++ [W8.of_int (s.`2 %/ W8.modulus ^ (s.`1 - 1))]).

op index_run (n i : int) (acc : W8.t list) =
  (iter n index_step (n, i, acc)).`3.

lemma index_runS (n i : int) (acc : W8.t list) :
  0 <= n =>
  index_run (n + 1) i acc =
  index_run n (i %% W8.modulus ^ n)
    (acc ++ [W8.of_int (i %/ W8.modulus ^ n)]).
proof.
move=> hn.
rewrite /index_run iterSr 1:/# /index_step /=.
by [].
qed.

lemma nth_alltuples_digit_step (n i : int) :
  0 <= n => 0 <= i < W8.modulus ^ (n + 1) =>
  nth [] (alltuples (n + 1) W8.all_words) i =
    W8.of_int (i %/ W8.modulus ^ n) ::
    nth [] (alltuples n W8.all_words) (i %% W8.modulus ^ n).
proof.
move=> hn hi.
rewrite (nth_alltuples_step n i) 1:hn 1:hi.
have hpowpos : 0 < W8.modulus ^ n by smt(expr_gt0).
have hpow : W8.modulus ^ (n + 1) = W8.modulus * W8.modulus ^ n
  by rewrite exprS 1:/#.
have hq : 0 <= i %/ W8.modulus ^ n < W8.modulus
  by rewrite divz_ge0 1:hpowpos ltz_divLR 1:hpowpos -hpow.
by rewrite nth_w8_all_words 1:hq.
qed.

lemma nth_explicit32 (i : int) :
  0 <= i < W8.modulus ^ 32 =>
  nth (Array32.of_list W8.zero []) explicit32 i =
  Array32.of_list W8.zero (nth [] tuples32 i).
proof.
move=> hi.
have hsize : size tuples32 = W8.modulus ^ 32
  by rewrite /tuples32 size_alltuples /W8.all_words size_map size_iota /=.
rewrite /explicit32
  (nth_map [] (Array32.of_list W8.zero []) (Array32.of_list W8.zero) i tuples32).
+ by rewrite hsize.
by [].
qed.

lemma index_run_correct (n i : int) (acc : W8.t list) :
  0 <= n => 0 <= i < W8.modulus ^ n =>
  index_run n i acc = acc ++ nth [] (alltuples n W8.all_words) i.
proof.
elim/natind: n i acc => [n hle | n hn ih] i acc hnonneg hi.
+ have n0 : n = 0 by smt().
  subst n.
  have i0 : i = 0 by rewrite expr0 in hi; smt().
  subst i.
  rewrite /index_run iter0 1:/#.
  rewrite alltuples_le0 1:/#.
  by rewrite /= cats0.
have hpowpos : 0 < W8.modulus ^ n by smt(expr_gt0).
have hmod1 : 0 <= i %% W8.modulus ^ n
  by apply modn_ge0; smt().
have hmod2 : i %% W8.modulus ^ n < W8.modulus ^ n
  by apply ltz_pmod; exact hpowpos.
have hmod : 0 <= i %% W8.modulus ^ n < W8.modulus ^ n
  by rewrite hmod1 hmod2.
rewrite index_runS 1:hn.
rewrite (ih (i %% W8.modulus ^ n)
  (acc ++ [W8.of_int (i %/ W8.modulus ^ n)])) 1:hn 1:hmod.
rewrite (nth_alltuples_digit_step n i) 1:hn 1:hi.
by rewrite -catA /=.
qed.

lemma nth_explicit32_index_run (i : int) :
  0 <= i < W8.modulus ^ 32 =>
  nth (Array32.of_list W8.zero []) explicit32 i =
  Array32.of_list W8.zero (index_run 32 i []).
proof.
move=> hi.
rewrite (nth_explicit32 i) 1:hi.
rewrite (index_run_correct 32 i []) 1:/# 1:hi /=.
by [].
qed.

lemma nth_explicit32_prefix (i : int) :
  0 <= i < 131075 =>
  nth (Array32.of_list W8.zero []) explicit32 i =
  Array32.of_list W8.zero (index_run 32 i []).
proof.
move=> hi.
have hcap : 131075 < W8.modulus ^ 32.
+ have := explicit32_headroom.
  by rewrite explicit32_card; smt().
by apply nth_explicit32_index_run; smt().
qed.

lemma index_run_size (n i : int) (acc : W8.t list) :
  0 <= n => size (index_run n i acc) = size acc + n.
proof.
elim/natind: n i acc => [n hle | n hn ih] i acc hnonneg.
+ have n0 : n = 0 by smt().
  subst n.
  by rewrite /index_run iter0 1:/# /=.
rewrite index_runS 1:hn.
rewrite (ih (i %% W8.modulus ^ n)
  (acc ++ [W8.of_int (i %/ W8.modulus ^ n)])) 1:hn.
by rewrite size_cat /=; smt().
qed.
