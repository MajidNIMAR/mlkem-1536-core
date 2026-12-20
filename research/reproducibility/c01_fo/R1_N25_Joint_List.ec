(* Generic projection of a total independent function on a distinct
   list of oracle addresses, verified by strict replay. *)
require import AllCore Distr DList List R1_N_Lazy_Eager
  R1_Seeded_Correction R1_PKE_Codec_Semantics.
from Jasmin require import JWord.

type ninput = R1_PKE_Codec_Semantics.bytes32 * W8.t.

lemma dfun_proj_nil
  (d : ninput -> R1_PKE_Algebra.poly distr) :
  (forall x, is_lossless (d x)) =>
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun d) (fun f => map f []) =
  djoinmap d [].
proof.
move=> hll.
rewrite /djoinmap /= djoin_nil.
apply dmap_cst.
by apply R1_N_Lazy_Eager.NE.MUniFinFun.dfun_ll.
qed.

lemma dfun_proj_list
  (d : ninput -> R1_PKE_Algebra.poly distr) (xs : ninput list) :
  uniq xs => (forall x, is_lossless (d x)) =>
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun d)
    (fun f => map f xs) = djoinmap d xs.
proof.
elim: xs d => [|x xs ih] d huniq hll.
- exact (dfun_proj_nil d hll).
have hx : ! mem xs x by move: huniq; rewrite /=; smt().
have huniqxs : uniq xs by move: huniq; rewrite /=; smt().
rewrite (R1_N_Lazy_Eager.NE.MUniFinFun.dfunE_dlet_fix1 d x).
rewrite dmap_dlet /=.
rewrite djoin_cons /= dmap_dprodE.
apply eq_dlet => // v.
have hllupd : forall y, is_lossless (d.[x <- dunit v] y).
- move=> y; case (y = x) => [->|hneq].
  + by rewrite fupdate_eq; apply dunit_ll.
  + by rewrite fupdate_neq 1:eq_sym //; apply hll.
have htail := ih (d.[x <- dunit v]) huniqxs hllupd.
have hmap : map (d.[x <- dunit v]) xs = map d xs.
- apply/eq_in_map => y hy.
  by rewrite fupdate_neq 1:eq_sym //; smt().
have hhead :
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun (d.[x <- dunit v]))
    (fun f => f x :: map f xs) =
  dmap (R1_N_Lazy_Eager.NE.MUniFinFun.dfun (d.[x <- dunit v]))
    (fun f => v :: map f xs).
- apply/eq_dmap_in => f hf.
  move: hf => /R1_N_Lazy_Eager.NE.MUniFinFun.dfun_supp /(_ x).
  by rewrite fupdate_eq supp_dunit.
rewrite hhead -(dmap_comp (fun f => map f xs) (fun ys => v :: ys)
  (R1_N_Lazy_Eager.NE.MUniFinFun.dfun (d.[x <- dunit v]))) /=.
rewrite htail /djoinmap hmap.
by [].
qed.
