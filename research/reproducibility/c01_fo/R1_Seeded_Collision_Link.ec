(* Link the collision event in the full correction experiment to two
   independent 256-bit seed draws. *)
require import AllCore R1_Seeded_Correction R1_Seed_Collision.

lemma seeded_collision_eq &m :
  Pr[SeededCorr.main() @ &m : res.`1] =
  Pr[SeedCollision.main() @ &m : res].
proof.
byequiv (: true ==> (res.`1){1} <=> res{2}) => //.
proc.
wp.
do 6! rnd{1}.
rnd.
rnd.
rnd{1}.
auto => />; smt(R1_FO_Explicit.d32_ll dnoise_poly_ll dnoise_vector_ll).
qed.

lemma seeded_collision_exact &m :
  Pr[SeededCorr.main() @ &m : res.`1] =
  R1_PreChallenge_Hit.eps_msg.
proof.
rewrite seeded_collision_eq.
exact (seed_collision_exact &m).
qed.

lemma seeded_failure_explicit &m :
  Pr[SeededCorr.main() @ &m : res.`2] <=
  Pr[IndependentCorr.main() @ &m : res.`2] +
    R1_PreChallenge_Hit.eps_msg.
proof.
have h := seeded_failure_le_independent_plus_collision &m.
rewrite seeded_collision_exact in h.
exact h.
qed.
