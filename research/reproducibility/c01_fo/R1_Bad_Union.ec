require import AllCore Distr List StdBigop StdOrder.
from JazzEC require import Array256.
import RealOrder.

module type Out = {
  proc main() : int Array256.t
}.

section.
declare module M <: Out.

lemma generic_union &m (P : int Array256.t -> int -> bool) (xs : int list) :
  Pr[M.main() @ &m : has (P res) xs] <=
  StdBigop.Bigreal.BRA.big predT
    (fun i => Pr[M.main() @ &m : P res i]) xs.
proof.
elim: xs => [|x xs ih].
+ by rewrite /= Pr[mu_false] StdBigop.Bigreal.BRA.big_nil.
rewrite /= StdBigop.Bigreal.BRA.big_cons /=.
have hor :
  Pr[M.main() @ &m : P res x \/ has (P res) xs] <=
  Pr[M.main() @ &m : P res x] +
  Pr[M.main() @ &m : has (P res) xs].
+ rewrite Pr[mu_or].
  have hge : 0%r <= Pr[M.main() @ &m : P res x /\ has (P res) xs]
    by rewrite Pr[mu_ge0].
  by smt().
have hsum :
  Pr[M.main() @ &m : P res x] +
  Pr[M.main() @ &m : has (P res) xs] <=
  Pr[M.main() @ &m : P res x] +
  StdBigop.Bigreal.BRA.big predT
    (fun i => Pr[M.main() @ &m : P res i]) xs.
+ by rewrite ler_add2l; exact ih.
apply (ler_trans (Pr[M.main() @ &m : P res x] +
  Pr[M.main() @ &m : has (P res) xs])).
+ exact hor.
exact hsum.
qed.

end section.
