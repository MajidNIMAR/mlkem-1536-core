(* Separate import and theorem-statement audit for the R1 KEM control model. *)
require import AllCore R1_PKE_Codec_Semantics R1_KEM_Control.

print honest_key_binding.
print enc_u_canonical.
print noncanonical_u_rejects.
print honest_roundtrip.
print keygen.
print encapsulate.
print decapsulate.

lemma independent_noncanonical_rejection (dk : expanded_key) (ct : ciphertext) :
  ! canonical_u ct => decapsulate dk ct = reject_j dk.`4 ct.
proof. by apply noncanonical_u_rejects. qed.

print independent_noncanonical_rejection.
