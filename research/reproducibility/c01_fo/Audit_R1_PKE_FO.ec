(* Import audit: the PKE operators are definitions rather than declarations. *)
require import AllCore R1_FO_Semantic_Adapter.

print R1_Ring.cancel_right.
print R1_PKE_Algebra.decryption_error_identity.
print R1_PKE_Semantics.kg_total.
print R1_PKE_Semantics.enc_total.
print R1_PKE_Semantics.decrypt_total.
print R1_PKE_Semantics.compression_delta_identity.
print R1_Enum_Explicit.explicit32_card.
print fo_cardinal_premise.
print R1_FO.conclusion_fo_mlkem.

lemma semantic_adapter_loaded :
  cap_q = 65536 /\ cap_Q = 393226 /\
  2 * cap_q + 1 = cap_q + cap_q + 1.
proof. by rewrite /cap_q /cap_Q; smt(). qed.
