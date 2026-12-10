(* Exact R1 bit-message embedding and recovery before PKE noise. *)
require import AllCore R1_RingCodec R1_ByteCodec R1_Quantize.
from Jasmin require import JWord.
from JazzEC require import Array32 Array256.

type plaintext = W8.t Array32.t.
type poly = R1_RingCodec.poly.

op message_bits (m : plaintext) : int Array256.t =
  R1_ByteCodec.decode1 m.
op message_coefficients (m : plaintext) : int Array256.t =
  Array256.init (fun i => R1_Quantize.decompress1 (message_bits m).[i]).
op message_poly (m : plaintext) : poly =
  R1_RingCodec.of_coefficients (message_coefficients m).

op recovered_bits (p : poly) : int Array256.t =
  Array256.init (fun i =>
    R1_Quantize.compress1 (R1_RingCodec.coefficients p).[i]).
op recover_message (p : poly) : plaintext =
  R1_ByteCodec.encode1 (recovered_bits p).

lemma message_coefficientsE (m : plaintext) i :
  0 <= i < 256 =>
  (message_coefficients m).[i] = R1_Quantize.decompress1 (message_bits m).[i].
proof. by move=> hi; rewrite /message_coefficients Array256.initiE. qed.

lemma recovered_bitsE (p : poly) i :
  0 <= i < 256 =>
  (recovered_bits p).[i] =
    R1_Quantize.compress1 (R1_RingCodec.coefficients p).[i].
proof. by move=> hi; rewrite /recovered_bits Array256.initiE. qed.

lemma message_coefficients_range (m : plaintext) i :
  0 <= i < 256 => 0 <= (message_coefficients m).[i] < 7681.
proof.
move=> hi; rewrite /message_coefficients Array256.initiE //.
apply R1_Quantize.decompress1_range.
by apply R1_ByteCodec.decode1_bit_range.
qed.

lemma coefficients_message_poly (m : plaintext) :
  R1_RingCodec.coefficients (message_poly m) = message_coefficients m.
proof.
rewrite /message_poly.
apply R1_RingCodec.coefficients_of_coefficients.
by move=> i hi; apply message_coefficients_range.
qed.

lemma recovered_bits_message_poly (m : plaintext) :
  recovered_bits (message_poly m) = message_bits m.
proof.
apply Array256.tP => i hi.
rewrite recovered_bitsE // coefficients_message_poly message_coefficientsE //.
by apply R1_Quantize.bit_quantizer_roundtrip;
   apply R1_ByteCodec.decode1_bit_range.
qed.

lemma recover_message_message_poly (m : plaintext) :
  recover_message (message_poly m) = m.
proof.
rewrite /recover_message recovered_bits_message_poly /message_bits.
by apply R1_ByteCodec.decode1_encode1_bytes.
qed.
