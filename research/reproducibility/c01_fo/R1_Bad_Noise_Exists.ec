(* Logical normal form for the already proved arbitrary-key noise event. *)
require import AllCore R1_Arbitrary_Noise_Bound.

lemma bad_noise_exists
  (pk : R1_PKE_Codec_Semantics.publickey)
  (sk : R1_PKE_Codec_Semantics.secretpke)
  (coins : R1_PKE_Codec_Semantics.bytes32) :
  R1_Arbitrary_Noise_Bound.bad_noise pk sk coins <=>
  exists i, 0 <= i < 256 /\
    (R1_Decode_Safety.centered_coeff
       (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins) i < -1799 \/
     1799 < R1_Decode_Safety.centered_coeff
       (R1_Arbitrary_Key_Noise.keypair_noise pk sk coins) i).
proof.
rewrite /R1_Arbitrary_Noise_Bound.bad_noise negb_forall.
apply/exists_iff => i.
by smt().
qed.
