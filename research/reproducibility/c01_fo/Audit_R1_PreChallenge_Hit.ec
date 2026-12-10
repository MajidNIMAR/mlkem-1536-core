(* Separate import audit of the narrow prechallenge hit inequality. *)
require import AllCore List Distr.
require import R1_PreChallenge_Hit.

print eps_msg_exact.
print point_mass.
print list_message_bound.
print good_hit_implies_message_in_decryptions.
print good_prechallenge_hit_bound.
print prechallenge_hit_bound_with_correction.

lemma independent_hit_bound
  (sk : skey) (l : ciphertext list)
  (challenge : R1_FO_Explicit.bytes32 -> ciphertext) (cap : int) :
  0 <= cap => size l <= cap =>
  mu R1_FO_Explicit.d32 (fun m => challenge m \in l)
    <= mu R1_FO_Explicit.d32 (fun m => dec sk (challenge m) <> m)
       + cap%r * eps_msg.
proof.
by apply prechallenge_hit_bound_with_correction.
qed.

print independent_hit_bound.
