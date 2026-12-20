(* Exact scheduled oracle calls: 12 under sigma, 13 under coins. *)
require import AllCore R1_N_Lazy_Eager R1_N25_PRG_Game
  R1_FO_Codec_Adapter R1_PKE_Codec_Semantics R1_Ideal_N_Bad_Law.
from Jasmin require import JWord.

op vec6 (a0 a1 a2 a3 a4 a5 : R1_PKE_Algebra.poly) :
  R1_PKE_Algebra.vector =
  R1_PKE_Algebra.M6.Vector.offunv (fun i =>
    if i = 0 then a0 else if i = 1 then a1 else
    if i = 2 then a2 else if i = 3 then a3 else
    if i = 4 then a4 else a5).

module N25D(G : R1_N_Lazy_Eager.NRO.RO) = {
  proc distinguish (u : unit) : bool = {
    var d, sigma, coins : R1_PKE_Codec_Semantics.bytes32;
    var s0, s1, s2, s3, s4, s5, k0, k1, k2, k3, k4, k5,
      r0, r1, r2, r3, r4, r5, c0, c1, c2, c3, c4, c5, z2 : R1_PKE_Algebra.poly;
    d <$ R1_FO_Codec_Adapter.d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ R1_FO_Codec_Adapter.d32;
    s0 <@ G.get((sigma, W8.of_int 0));
    s1 <@ G.get((sigma, W8.of_int 1));
    s2 <@ G.get((sigma, W8.of_int 2));
    s3 <@ G.get((sigma, W8.of_int 3));
    s4 <@ G.get((sigma, W8.of_int 4));
    s5 <@ G.get((sigma, W8.of_int 5));
    k0 <@ G.get((sigma, W8.of_int 6));
    k1 <@ G.get((sigma, W8.of_int 7));
    k2 <@ G.get((sigma, W8.of_int 8));
    k3 <@ G.get((sigma, W8.of_int 9));
    k4 <@ G.get((sigma, W8.of_int 10));
    k5 <@ G.get((sigma, W8.of_int 11));
    r0 <@ G.get((coins, W8.of_int 0));
    r1 <@ G.get((coins, W8.of_int 1));
    r2 <@ G.get((coins, W8.of_int 2));
    r3 <@ G.get((coins, W8.of_int 3));
    r4 <@ G.get((coins, W8.of_int 4));
    r5 <@ G.get((coins, W8.of_int 5));
    c0 <@ G.get((coins, W8.of_int 6));
    c1 <@ G.get((coins, W8.of_int 7));
    c2 <@ G.get((coins, W8.of_int 8));
    c3 <@ G.get((coins, W8.of_int 9));
    c4 <@ G.get((coins, W8.of_int 10));
    c5 <@ G.get((coins, W8.of_int 11));
    z2 <@ G.get((coins, W8.of_int 12));
    return R1_Ideal_N_Bad_Law.bad_eta
      (vec6 s0 s1 s2 s3 s4 s5)
      (vec6 k0 k1 k2 k3 k4 k5)
      (vec6 r0 r1 r2 r3 r4 r5)
      (vec6 c0 c1 c2 c3 c4 c5) z2;
  }
}.

lemma n25_lazy_eager &m :
  Pr[R1_N_Lazy_Eager.NRO.MainD(N25D,R1_N_Lazy_Eager.NRO.RO)
    .distinguish() @ &m : res] =
  Pr[R1_N_Lazy_Eager.NRO.MainD(N25D,R1_N_Lazy_Eager.NE.FunRO)
    .distinguish() @ &m : res].
proof.
exact (R1_N_Lazy_Eager.lazy_n_to_eager N25D &m idfun).
qed.
