(* Import-only audit of the FO clone with the defined CBD byte conversion. *)
require import AllCore R1_FO_Sampler_Adapter.

print R1_PKE_Sampler_Semantics.noise_poly.
print R1_PKE_Sampler_Semantics.kg_total.
print R1_PKE_Sampler_Semantics.enc_total.
print R1_PKE_Sampler_Semantics.decrypt_total.
print R1_FO.conclusion_fo_mlkem.

lemma sampler_fo_loaded : cap_q = 65536 /\ cap_Q = 393226.
proof. by rewrite /cap_q /cap_Q; smt(). qed.

print sampler_fo_loaded.
