(* Deterministic algebraic PKE model for R1, with exact q=7681, n=256,
   rank 6. The declared seed expansion, SHAKE sampling, serialization and
   message conversion are interfaces, not facts about fixed Rust binaries.
   In particular matrix sampling here is total; an unbounded/capped
   rejection-sampling comparison remains an explicit obligation. *)
require import AllCore R1_PKE_Algebra.
from Jasmin require import JWord.
from JazzEC require import Array32 Array160 Array416.
import R1_PKE_Algebra.M6.Vector.

type bytes32 = W8.t Array32.t.
type polybytes = W8.t Array416.t.
type polyvecbytes = polybytes * polybytes * polybytes * polybytes * polybytes * polybytes.
type publickey = polyvecbytes * bytes32.
type secretpke = polyvecbytes.
type ciphertext = polyvecbytes * W8.t Array160.t.
type plaintext = bytes32.
type randomness = bytes32.

(* Interfaces to be instantiated with the exact tagged SHA3/SHAKE programs. *)
op kg_expand : bytes32 -> bytes32 * bytes32.
op uniform_poly : bytes32 -> int -> int -> R1_PKE_Algebra.poly.
op noise_poly : bytes32 -> int -> R1_PKE_Algebra.poly.
op message_poly : plaintext -> R1_PKE_Algebra.poly.
op recover_message : R1_PKE_Algebra.poly -> plaintext.

(* 13-bit canonical vector format, 5-bit v format, and their decoders.
   These are declared because this module proves no bit-level codec theorem. *)
op encode_vector : R1_PKE_Algebra.vector -> polyvecbytes.
op decode_vector : polyvecbytes -> R1_PKE_Algebra.vector.
op compress_v5 : R1_PKE_Algebra.poly -> W8.t Array160.t.
op decompress_v5 : W8.t Array160.t -> R1_PKE_Algebra.poly.

(* The arguments i,j follow the R1 source: uniform(rho,i,j) for A[i,j]. *)
op matrix_from_rho (rho : bytes32) : R1_PKE_Algebra.matrix =
  R1_PKE_Algebra.M6.Matrix.offunm (fun i j => uniform_poly rho i j).
op noise_vector (seed : bytes32) (base : int) : R1_PKE_Algebra.vector =
  R1_PKE_Algebra.M6.Vector.offunv (fun i => noise_poly seed (base + i)).

(* Exact role schedule: keygen s=nonces 0..5, e=6..11;
   encryption r=0..5, e1=6..11, e2=12. *)
op kg_total (d : bytes32) : publickey * secretpke =
  let (rho, sigma) = kg_expand d in
  let a = matrix_from_rho rho in
  let s = noise_vector sigma 0 in
  let e = noise_vector sigma 6 in
  ((encode_vector (R1_PKE_Algebra.key_t a s e), rho), encode_vector s).

op enc_total (coins : randomness) (pk : publickey) (m : plaintext) : ciphertext =
  let (encoded_t, rho) = pk in
  let a = matrix_from_rho rho in
  let t = decode_vector encoded_t in
  let r = noise_vector coins 0 in
  let e1 = noise_vector coins 6 in
  let e2 = noise_poly coins 12 in
  let u = R1_PKE_Algebra.encrypt_u a r e1 in
  let v = R1_PKE_Algebra.encrypt_v t r e2 (message_poly m) in
  (encode_vector u, compress_v5 v).

op decrypt_total (sk : secretpke) (ct : ciphertext) : plaintext =
  let (encoded_u, encoded_v) = ct in
  recover_message
    (R1_PKE_Algebra.decrypt_raw (decode_vector sk)
       (decode_vector encoded_u) (decompress_v5 encoded_v)).

op dec_total (sk : secretpke) (ct : ciphertext) : plaintext option =
  Some (decrypt_total sk ct).

(* The compression residual is defined exactly. No bound on it is asserted. *)
op compression_delta (v : R1_PKE_Algebra.poly) : R1_PKE_Algebra.poly =
  R1_Ring.add (decompress_v5 (compress_v5 v)) (R1_Ring.neg v).

lemma compression_delta_identity (v : R1_PKE_Algebra.poly) :
  R1_Ring.add v (compression_delta v) = decompress_v5 (compress_v5 v).
proof.
rewrite /compression_delta.
by smt(R1_Ring.cancel_right R1_Ring.add_assoc R1_Ring.add_comm).
qed.

lemma nonce_schedule_keygen (sigma : bytes32) i :
  0 <= i < 6 =>
  (noise_vector sigma 0).[i] = noise_poly sigma i /\
  (noise_vector sigma 6).[i] = noise_poly sigma (6+i).
proof.
move=> hi; rewrite /noise_vector.
by rewrite !R1_PKE_Algebra.M6.Vector.offunvE //; smt().
qed.

lemma nonce_schedule_encrypt (coins : bytes32) i :
  0 <= i < 6 =>
  (noise_vector coins 0).[i] = noise_poly coins i /\
  (noise_vector coins 6).[i] = noise_poly coins (6+i).
proof.
move=> hi; rewrite /noise_vector.
by rewrite !R1_PKE_Algebra.M6.Vector.offunvE //; smt().
qed.
