(* Exact mathematical quantizers corresponding to R1's q=7681, widths 5/1.
   This does not yet prove the reciprocal-division Rust implementation. *)
require import AllCore IntDiv.

op q : int = 7681.
op compress5 (x : int) : int = ((32 * x + 3840) %/ q) %% 32.
op decompress5 (c : int) : int = (c * q + 16) %/ 32.
op residual5 (x : int) : int = (decompress5 (compress5 x) - x) %% q.
op centered_residual5 (x : int) : int =
  if residual5 x <= 3840 then residual5 x else residual5 x - q.

op compress1 (x : int) : int = ((2 * x + 3840) %/ q) %% 2.
op decompress1 (c : int) : int = (c * q + 1) %/ 2.

lemma compress5_range x : 0 <= compress5 x < 32.
proof. rewrite /compress5; smt(modz_ge0 ltz_pmod). qed.

lemma compress1_range x : 0 <= compress1 x < 2.
proof. rewrite /compress1; smt(modz_ge0 ltz_pmod). qed.

lemma decompress5_range c :
  0 <= c < 32 => 0 <= decompress5 c < q.
proof. rewrite /decompress5 /q; smt(). qed.

lemma decompress1_range c :
  0 <= c < 2 => 0 <= decompress1 c < q.
proof. rewrite /decompress1 /q; smt(). qed.

lemma bit_quantizer_roundtrip c :
  0 <= c < 2 => compress1 (decompress1 c) = c.
proof. rewrite /compress1 /decompress1 /q; smt(). qed.

lemma residual5_bound x :
  0 <= x < q => residual5 x <= 120 \/ q - 120 <= residual5 x.
proof.
rewrite /residual5 /compress5 /decompress5 /q.
by smt().
qed.

lemma residual5_attained : residual5 3721 = 120.
proof. by rewrite /residual5 /compress5 /decompress5 /q /# . qed.

lemma centered_residual5_bound x :
  0 <= x < q => -120 <= centered_residual5 x <= 120.
proof.
move=> hx; rewrite /centered_residual5.
have hr := residual5_bound x hx.
have range : 0 <= residual5 x < q
  by rewrite /residual5; smt(modz_ge0 ltz_pmod).
by smt().
qed.

lemma bit_decision_window b err :
  0 <= b < 2 => -1919 <= err <= 1919 =>
  compress1 ((decompress1 b + err) %% q) = b.
proof.
rewrite /compress1 /decompress1 /q.
by smt().
qed.

lemma bit_decision_from_certified_radius b base rounding :
  0 <= b < 2 => -1799 <= base <= 1799 => -120 <= rounding <= 120 =>
  compress1 ((decompress1 b + base + rounding) %% q) = b.
proof.
move=> hb hbase hround.
by smt(bit_decision_window).
qed.

lemma bit_decision_with_exact_rounding b base x :
  0 <= b < 2 => -1799 <= base <= 1799 => 0 <= x < q =>
  compress1 ((decompress1 b + base + centered_residual5 x) %% q) = b.
proof.
move=> hb hbase hx.
by smt(centered_residual5_bound bit_decision_from_certified_radius).
qed.
