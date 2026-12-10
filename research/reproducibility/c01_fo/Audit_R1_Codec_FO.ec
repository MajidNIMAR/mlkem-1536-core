(* Independent import audit for the defined R1 bit codecs and FO adapter. *)
require import AllCore R1_FO_Codec_Adapter.

print R1_ByteCodec.encode13_decode13_coefficients.
print R1_ByteCodec.decode13_encode13_bytes.
print R1_RingCodec.decode_poly_encode_poly.
print R1_VectorCodec.decode_vector_encode_vector.
print R1_Quantize.residual5_bound.
print R1_Quantize.residual5_attained.
print R1_Quantize.centered_residual5_bound.
print R1_Quantize.bit_decision_from_certified_radius.
print R1_Quantize.bit_decision_with_exact_rounding.
print R1_PolyCompression.coefficient_residual5_exact.
print R1_PolyCompression.coefficient_residual5_bound.
print R1_MessageCodec.recover_message_message_poly.

print R1_PKE_Codec_Semantics.encode_vector.
print R1_PKE_Codec_Semantics.decode_vector.
print R1_PKE_Codec_Semantics.compress_v5.
print R1_PKE_Codec_Semantics.decompress_v5.
print R1_PKE_Codec_Semantics.message_poly.
print R1_PKE_Codec_Semantics.recover_message.
print R1_PKE_Codec_Semantics.kg_total.
print R1_PKE_Codec_Semantics.enc_total.
print R1_PKE_Codec_Semantics.decrypt_total.

print fo_cardinal_premise.
print R1_FO.conclusion_fo_mlkem.

lemma codec_adapter_loaded : cap_q = 65536 /\ cap_Q = 393226.
proof. by rewrite /cap_q /cap_Q; smt(). qed.
