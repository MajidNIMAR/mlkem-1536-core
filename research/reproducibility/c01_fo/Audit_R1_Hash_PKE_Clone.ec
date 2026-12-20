(* External audit of the exact R1 algebraic PKE equalities and the cloned
   hashed-PKE CPA theorem. This imports only the private strict source. *)
require import AllCore R1_Hash_PKE_Clone.

print R1_Hash_PKE_Clone.r1_kg_eq.
print R1_Hash_PKE_Clone.r1_enc_eq.
print R1_Hash_PKE_Clone.r1_dec_eq.
print R1_Hash_PKE_Clone.R1Hash.main_theorem.

lemma audit_loaded : true by trivial.
