(* Ideal-N noise-only correction experiment. The KG output is unrestricted:
   rho and sigma may be correlated. Coins are an independent ideal 256-bit
   value. The N outputs are independent except for repeated (seed,nonce)
   inputs when sigma=coins. This is a model, not fixed SHAKE. *)
require import AllCore Distr R1_Seeded_Correction R1_PreChallenge_Hit
  R1_Noise_Only_Deterministic R1_Decode_Safety
  R1_Arbitrary_Noise_Bound R1_Honest_Keypair_Noise.

op bad_eta (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly) : bool =
  ! (forall i, 0 <= i < 256 =>
    -1799 <= R1_Decode_Safety.centered_coeff
      (R1_Noise_Only_Deterministic.noise_eta s e r e1 e2) i <= 1799).

lemma honest_bad_eq (rho : R1_PKE_Codec_Semantics.bytes32)
  (s e : R1_PKE_Algebra.vector)
  (coins : R1_PKE_Codec_Semantics.bytes32) :
  R1_Arbitrary_Noise_Bound.bad_noise
    (R1_PKE_Codec_Semantics.encode_vector
      (R1_PKE_Algebra.key_t
        (R1_PKE_Codec_Semantics.matrix_from_rho rho) s e),rho)
    (R1_PKE_Codec_Semantics.encode_vector s) coins =
  bad_eta s e
    (R1_PKE_Codec_Semantics.noise_vector coins 0)
    (R1_PKE_Codec_Semantics.noise_vector coins 6)
    (R1_PKE_Codec_Semantics.noise_poly coins 12).
proof.
rewrite /R1_Arbitrary_Noise_Bound.bad_noise /bad_eta.
by rewrite R1_Honest_Keypair_Noise.honest_keypair_noise.
qed.

module BadAlone = {
  proc main() : bool = {
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return bad_eta s e r e1 e2;
  }
}.

module IndependentKG = {
  proc main() : bool * bool = {
    var d, coins, sigma : R1_PKE_Codec_Semantics.bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    d <$ d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ d32;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return (sigma = coins, bad_eta s e r e1 e2);
  }
}.

module SeededKG = {
  proc main() : bool * bool = {
    var d, coins, sigma : R1_PKE_Codec_Semantics.bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    d <$ d32;
    sigma <- (R1_PKE_Codec_Semantics.kg_expand d).`2;
    coins <$ d32;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return (sigma = coins,
      if sigma = coins then bad_eta s e s e e2
      else bad_eta s e r e1 e2);
  }
}.

lemma same_bad_without_collision &m :
  Pr[SeededKG.main() @ &m : res.`2 /\ !res.`1] =
  Pr[IndependentKG.main() @ &m : res.`2 /\ !res.`1].
proof.
byequiv (: true ==>
  (res.`2 /\ !res.`1){1} <=> (res.`2 /\ !res.`1){2}) => //.
proc.
by auto => />; smt().
qed.

lemma seeded_bad_le_independent_plus_collision &m :
  Pr[SeededKG.main() @ &m : res.`2] <=
  Pr[IndependentKG.main() @ &m : res.`2] +
  Pr[SeededKG.main() @ &m : res.`1].
proof.
have hsplit :
  Pr[SeededKG.main() @ &m : res.`2] =
  Pr[SeededKG.main() @ &m : res.`2 /\ res.`1] +
  Pr[SeededKG.main() @ &m : res.`2 /\ !res.`1].
+ by rewrite Pr[mu_split res.`1] => /#.
have hcoll :
  Pr[SeededKG.main() @ &m : res.`2 /\ res.`1] <=
  Pr[SeededKG.main() @ &m : res.`1].
+ by rewrite Pr[mu_sub] => /#.
have hind :
  Pr[IndependentKG.main() @ &m : res.`2 /\ !res.`1] <=
  Pr[IndependentKG.main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
have hsame := same_bad_without_collision &m.
by smt().
qed.

lemma independent_kg_badalone &m :
  Pr[IndependentKG.main() @ &m : res.`2] =
  Pr[BadAlone.main() @ &m : res].
proof.
byequiv (: true ==> (res.`2){1} = res{2}) => //.
proc.
wp.
do 5! rnd.
rnd{1}.
by auto => />; smt(R1_FO_Explicit.d32_ll).
qed.

module KGCollision = {
  proc main() : bool = {
    var d, coins : R1_PKE_Codec_Semantics.bytes32;
    d <$ d32;
    coins <$ d32;
    return (R1_PKE_Codec_Semantics.kg_expand d).`2 = coins;
  }
}.

lemma kg_collision_exact &m :
  Pr[KGCollision.main() @ &m : res] =
    R1_PreChallenge_Hit.eps_msg.
proof.
byphoare => //.
proc.
rnd.
rnd.
auto => />.
have hpoint : forall x, mu d32 ((=) x) = R1_PreChallenge_Hit.eps_msg.
+ move=> x.
  rewrite (mu_eq _ _ (pred1 x)) 1:/#.
  exact (R1_PreChallenge_Hit.point_mass x).
have -> : (fun x,
  mu d32 ((=) (R1_PKE_Codec_Semantics.kg_expand x).`2) =
    R1_PreChallenge_Hit.eps_msg) = predT.
+ by apply fun_ext => x; rewrite hpoint /predT.
by exact R1_FO_Explicit.d32_ll.
qed.

lemma seeded_collision_eq &m :
  Pr[SeededKG.main() @ &m : res.`1] =
  Pr[KGCollision.main() @ &m : res].
proof.
byequiv (: true ==> (res.`1){1} <=> res{2}) => //.
proc.
wp.
do 5! rnd{1}.
rnd.
by auto => />; smt(R1_FO_Explicit.d32_ll dnoise_poly_ll dnoise_vector_ll).
qed.

lemma ideal_n_bad_bound &m :
  Pr[SeededKG.main() @ &m : res.`2] <=
  Pr[BadAlone.main() @ &m : res] +
    R1_PreChallenge_Hit.eps_msg.
proof.
have h := seeded_bad_le_independent_plus_collision &m.
rewrite (independent_kg_badalone &m)
  (seeded_collision_eq &m) (kg_collision_exact &m) in h.
exact h.
qed.
