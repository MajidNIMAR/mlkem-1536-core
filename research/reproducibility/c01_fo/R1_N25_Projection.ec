(* Local facts needed for the joint 25-output projection.  Neither this
   file nor its helper lemmas claim that fixed SHAKE is an ideal oracle. *)
require import AllCore R1_N25_Lazy_Instance R1_N25_PRG_Game
  R1_N_Lazy_Eager R1_PKE_Codec_Semantics.
from Jasmin require import JWord.

lemma nonce13_injective (i j : int) :
  0 <= i < 13 => 0 <= j < 13 =>
  W8.of_int i = W8.of_int j => i = j.
proof.
move=> hi hj heq.
have hti : 0 <= i < W8.modulus by smt().
have htj : 0 <= j < W8.modulus by smt().
have heq' : W8.to_uint (W8.of_int i) = W8.to_uint (W8.of_int j)
  by rewrite heq.
rewrite (W8.to_uintK_small i hti) (W8.to_uintK_small j htj) in heq'.
exact heq'.
qed.

(* A total-function view of the same 25 calls.  This is a syntactic
   normalization; the projection law to Ideal25 is a separate theorem. *)
op table_vec6
  (f : (R1_PKE_Codec_Semantics.bytes32 * W8.t) -> R1_PKE_Algebra.poly)
  (seed : R1_PKE_Codec_Semantics.bytes32) (base : int) :
  R1_PKE_Algebra.vector =
  R1_N25_Lazy_Instance.vec6
    (f (seed, W8.of_int (base + 0)))
    (f (seed, W8.of_int (base + 1)))
    (f (seed, W8.of_int (base + 2)))
    (f (seed, W8.of_int (base + 3)))
    (f (seed, W8.of_int (base + 4)))
    (f (seed, W8.of_int (base + 5))).

op table_bad
  (f : (R1_PKE_Codec_Semantics.bytes32 * W8.t) -> R1_PKE_Algebra.poly)
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) : bool =
  R1_Ideal_N_Bad_Law.bad_eta
    (table_vec6 f sigma 0) (table_vec6 f sigma 6)
    (table_vec6 f coins 0) (table_vec6 f coins 6)
    (f (coins, W8.of_int 12)).

module N25Total = {
  proc main() : bool = {
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    R1_N_Lazy_Eager.NE.FunRO.init();
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    return table_bad R1_N_Lazy_Eager.NE.FunRO.f sigma coins;
  }
}.

equiv eager_total_eq :
  R1_N_Lazy_Eager.NRO.MainD(R1_N25_Lazy_Instance.N25D,
    R1_N_Lazy_Eager.NE.FunRO).distinguish ~ N25Total.main :
  true ==> ={res}.
proof.
proc.
inline R1_N25_Lazy_Instance.N25D(R1_N_Lazy_Eager.NE.FunRO).distinguish.
inline R1_N_Lazy_Eager.NE.FunRO.get.
inline R1_N_Lazy_Eager.NE.FunRO.init.
auto => />.
qed.

lemma n25_lazy_total_prob &m :
  Pr[R1_N_Lazy_Eager.NRO.MainD(R1_N25_Lazy_Instance.N25D,
    R1_N_Lazy_Eager.NRO.RO).distinguish() @ &m : res] =
  Pr[N25Total.main() @ &m : res].
proof.
rewrite (R1_N25_Lazy_Instance.n25_lazy_eager &m).
by byequiv eager_total_eq => //.
qed.

lemma nonce13_query_alias
  (sigma coins : R1_PKE_Codec_Semantics.bytes32) (i j : int) :
  0 <= i < 13 => 0 <= j < 13 =>
  (sigma, W8.of_int i) = (coins, W8.of_int j) <=>
  sigma = coins /\ i = j.
proof.
move=> hi hj.
split.
- move=> h; have hs : sigma = coins by case: h => /=.
  have hn : W8.of_int i = W8.of_int j by case: h => /=.
  by split => //; exact (nonce13_injective i j hi hj hn).
- by move=> [-> ->].
qed.

lemma vec6_noise_vector
  (seed : R1_PKE_Codec_Semantics.bytes32) (base : int) :
  R1_N25_Lazy_Instance.vec6
    (R1_PKE_Codec_Semantics.noise_poly seed base)
    (R1_PKE_Codec_Semantics.noise_poly seed (base + 1))
    (R1_PKE_Codec_Semantics.noise_poly seed (base + 2))
    (R1_PKE_Codec_Semantics.noise_poly seed (base + 3))
    (R1_PKE_Codec_Semantics.noise_poly seed (base + 4))
    (R1_PKE_Codec_Semantics.noise_poly seed (base + 5)) =
  R1_PKE_Codec_Semantics.noise_vector seed base.
proof.
apply/R1_PKE_Algebra.M6.Vector.eq_vectorP => i hi.
rewrite /R1_N25_Lazy_Instance.vec6
  /R1_PKE_Codec_Semantics.noise_vector
  !R1_PKE_Algebra.M6.Vector.offunvE //=.
by smt().
qed.
