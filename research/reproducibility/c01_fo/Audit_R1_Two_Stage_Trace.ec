(* Independent import and theorem-statement audit. *)
require import AllCore List Distr RealSeries.
require import R1_Two_Stage_Trace.

print pre_trace_equal_until_hit.
print full_post_outputs_equal_off_hit.
print local_pre_query_cap.
print local_pre_hit_bound.
print full_post_mu_gap.
print post_full_mu_gap.
print two_world_advantage_gap.
print two_world_advantage_gap_reverse.
print joint_conditional_mu.
print joint_pre_hit_bound.
print two_world_advantage_with_correction.
print two_world_advantage_with_correction_reverse.

lemma independent_two_world_statement (pre_fuel post_fuel : int) :
  0 <= pre_fuel => is_lossless dsetup =>
  mu joint (full_pred true pre_fuel post_fuel) -
    mu joint (full_pred false pre_fuel post_fuel) <=
  mu joint (post_pred true pre_fuel post_fuel) -
    mu joint (post_pred false pre_fuel post_fuel) +
    2%r * (mu joint correction_pred +
      pre_fuel%r * R1_PreChallenge_Hit.eps_msg).
proof.
by apply two_world_advantage_with_correction.
qed.

print independent_two_world_statement.

lemma independent_reverse_statement (pre_fuel post_fuel : int) :
  0 <= pre_fuel => is_lossless dsetup =>
  mu joint (post_pred true pre_fuel post_fuel) -
    mu joint (post_pred false pre_fuel post_fuel) <=
  mu joint (full_pred true pre_fuel post_fuel) -
    mu joint (full_pred false pre_fuel post_fuel) +
    2%r * (mu joint correction_pred +
      pre_fuel%r * R1_PreChallenge_Hit.eps_msg).
proof.
by apply two_world_advantage_with_correction_reverse.
qed.

print independent_reverse_statement.
