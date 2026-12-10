(* Exact mathematical width-5 R1 ciphertext component. *)
require import AllCore IntDiv R1_RingCodec R1_Quantize R1_ByteCodec.
from Jasmin require import JWord.
from JazzEC require import Array160 Array256.

type poly = R1_RingCodec.poly.

op compressed_coefficients (p : poly) : int Array256.t =
  Array256.init (fun i =>
    R1_Quantize.compress5 (R1_RingCodec.coefficients p).[i]).

op decompressed_coefficients (a : int Array256.t) : int Array256.t =
  Array256.init (fun i => R1_Quantize.decompress5 a.[i]).

op compress_v5 (p : poly) : W8.t Array160.t =
  R1_ByteCodec.encode5 (compressed_coefficients p).

op decompress_v5 (a : W8.t Array160.t) : poly =
  R1_RingCodec.of_coefficients
    (decompressed_coefficients (R1_ByteCodec.decode5 a)).

lemma compressed_coefficientsE (p : poly) i :
  0 <= i < 256 =>
  (compressed_coefficients p).[i] =
    R1_Quantize.compress5 (R1_RingCodec.coefficients p).[i].
proof. by move=> hi; rewrite /compressed_coefficients Array256.initiE. qed.

lemma decompressed_coefficientsE (a : int Array256.t) i :
  0 <= i < 256 =>
  (decompressed_coefficients a).[i] = R1_Quantize.decompress5 a.[i].
proof. by move=> hi; rewrite /decompressed_coefficients Array256.initiE. qed.

lemma compressed_coefficients_range (p : poly) i :
  0 <= i < 256 => 0 <= (compressed_coefficients p).[i] < 32.
proof.
move=> hi; rewrite /compressed_coefficients Array256.initiE //.
by apply R1_Quantize.compress5_range.
qed.

lemma decompressed_coefficients_range (a : int Array256.t) :
  (forall i, 0 <= i < 256 => 0 <= a.[i] < 32) =>
  forall i, 0 <= i < 256 =>
    0 <= (decompressed_coefficients a).[i] < 7681.
proof.
move=> ha i hi; rewrite /decompressed_coefficients Array256.initiE //.
by apply R1_Quantize.decompress5_range; apply ha.
qed.

lemma compressed_bytes_roundtrip (p : poly) :
  R1_ByteCodec.decode5 (compress_v5 p) = compressed_coefficients p.
proof.
rewrite /compress_v5.
apply/eq_sym/R1_ByteCodec.encode5_decode5_coefficients.
by move=> i hi; apply compressed_coefficients_range.
qed.

lemma decompressed_compressed_coefficients (p : poly) :
  R1_RingCodec.coefficients (decompress_v5 (compress_v5 p)) =
  decompressed_coefficients (compressed_coefficients p).
proof.
rewrite /decompress_v5 compressed_bytes_roundtrip.
apply R1_RingCodec.coefficients_of_coefficients.
by apply decompressed_coefficients_range; move=> i hi;
   apply compressed_coefficients_range.
qed.

lemma coefficient_residual5_exact (p : poly) i :
  0 <= i < 256 =>
  ((R1_RingCodec.coefficients (decompress_v5 (compress_v5 p))).[i] -
   (R1_RingCodec.coefficients p).[i]) %% 7681 =
  R1_Quantize.residual5 (R1_RingCodec.coefficients p).[i].
proof.
move=> hi; rewrite decompressed_compressed_coefficients.
rewrite decompressed_coefficientsE // compressed_coefficientsE //.
qed.

lemma coefficient_residual5_bound (p : poly) i :
  0 <= i < 256 =>
  let r = ((R1_RingCodec.coefficients (decompress_v5 (compress_v5 p))).[i] -
           (R1_RingCodec.coefficients p).[i]) %% 7681 in
  r <= 120 \/ 7681 - 120 <= r.
proof.
move=> hi /=; rewrite coefficient_residual5_exact //.
by apply R1_Quantize.residual5_bound;
   apply R1_RingCodec.coefficients_canonical.
qed.
