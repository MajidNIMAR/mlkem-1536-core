(* Ideal-noise correction with an arbitrary joint law of (rho,sigma).
   Only the fresh encryption coins are uniformly independent.  The games
   are ideal-noise interfaces, not the fixed SHAKE implementation. *)
require import AllCore Distr R1_PKE_Codec_Semantics
  R1_PreChallenge_Hit R1_Seeded_Correction.

op dkg : (bytes32 * bytes32) distr.

module IndependentKGNoise = {
  proc main() : bool * bool = {
    var kg : bytes32 * bytes32;
    var coins, m : bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    kg <$ dkg;
    coins <$ d32;
    m <$ d32;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return (kg.`2 = coins,
      correction_failure kg.`1 s e r e1 e2 m);
  }
}.

module SeededKGNoise = {
  proc main() : bool * bool = {
    var kg : bytes32 * bytes32;
    var coins, m : bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    kg <$ dkg;
    coins <$ d32;
    m <$ d32;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return (kg.`2 = coins,
      if kg.`2 = coins
      then correction_failure kg.`1 s e s e e2 m
      else correction_failure kg.`1 s e r e1 e2 m);
  }
}.

module KGSeedCollision = {
  proc main() : bool = {
    var kg : bytes32 * bytes32;
    var coins : bytes32;
    kg <$ dkg;
    coins <$ d32;
    return kg.`2 = coins;
  }
}.

lemma arbitrary_kg_seed_collision_exact &m :
  is_lossless dkg =>
  Pr[KGSeedCollision.main() @ &m : res] =
    R1_PreChallenge_Hit.eps_msg.
proof.
move=> dkg_ll.
byphoare => //.
proc.
rnd.
rnd.
auto => />.
have hpoint : forall x, mu d32 ((=) x) = R1_PreChallenge_Hit.eps_msg.
+ move=> x.
  rewrite (mu_eq _ _ (pred1 x)) 1:/#.
  exact (R1_PreChallenge_Hit.point_mass x).
have -> : (fun (x : bytes32 * bytes32),
  mu d32 ((=) x.`2) = R1_PreChallenge_Hit.eps_msg) = predT.
+ by apply fun_ext => x; rewrite hpoint /predT.
by exact dkg_ll.
qed.

lemma arbitrary_kg_same_failure_without_collision &m :
  Pr[SeededKGNoise.main() @ &m : res.`2 /\ !res.`1] =
  Pr[IndependentKGNoise.main() @ &m : res.`2 /\ !res.`1].
proof.
byequiv (: true ==>
  (res.`2 /\ !res.`1){1} <=> (res.`2 /\ !res.`1){2}) => //.
proc.
by auto => />; smt().
qed.

lemma arbitrary_kg_seeded_failure_le_independent_plus_collision &m :
  Pr[SeededKGNoise.main() @ &m : res.`2] <=
  Pr[IndependentKGNoise.main() @ &m : res.`2] +
  Pr[SeededKGNoise.main() @ &m : res.`1].
proof.
have hsplit :
  Pr[SeededKGNoise.main() @ &m : res.`2] =
  Pr[SeededKGNoise.main() @ &m : res.`2 /\ res.`1] +
  Pr[SeededKGNoise.main() @ &m : res.`2 /\ !res.`1].
+ by rewrite Pr[mu_split res.`1] => /#.
have hcoll :
  Pr[SeededKGNoise.main() @ &m : res.`2 /\ res.`1] <=
  Pr[SeededKGNoise.main() @ &m : res.`1].
+ by rewrite Pr[mu_sub] => /#.
have hind :
  Pr[IndependentKGNoise.main() @ &m : res.`2 /\ !res.`1] <=
  Pr[IndependentKGNoise.main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
have hsame := arbitrary_kg_same_failure_without_collision &m.
by smt().
qed.

lemma arbitrary_kg_seeded_collision_eq &m :
  Pr[SeededKGNoise.main() @ &m : res.`1] =
  Pr[KGSeedCollision.main() @ &m : res].
proof.
byequiv (: true ==> (res.`1){1} <=> res{2}) => //.
proc.
wp.
do 6! rnd{1}.
rnd.
rnd.
by auto => />; smt(R1_FO_Explicit.d32_ll dnoise_poly_ll dnoise_vector_ll).
qed.

lemma arbitrary_kg_seeded_failure_explicit &m (bound : real) :
  is_lossless dkg =>
  Pr[IndependentKGNoise.main() @ &m : res.`2] <= bound =>
  Pr[SeededKGNoise.main() @ &m : res.`2] <=
    bound + R1_PreChallenge_Hit.eps_msg.
proof.
move=> dkg_ll hcert.
have h := arbitrary_kg_seeded_failure_le_independent_plus_collision &m.
rewrite (arbitrary_kg_seeded_collision_eq &m)
  (arbitrary_kg_seed_collision_exact &m dkg_ll) in h.
by smt().
qed.
