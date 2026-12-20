require import AllCore.

lemma factor256 (bound : real) :
  256%r * (bound / 256%r) = bound.
proof.
by smt().
qed.
