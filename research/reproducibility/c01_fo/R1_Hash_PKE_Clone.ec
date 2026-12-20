(* Candidate instantiation of the generic hashed-matrix PKE reduction.
   No concrete hardness or fixed-function claim follows from loading it. *)
require import AllCore Distr R1_Ring R1_PKE_Algebra R1_PKE_Codec_Semantics
  R1_VectorCodec R1_Seeded_Correction R1_FO_Codec_Adapter.
from Jasmin require import JWord.
from JazzEC require import Array32.
require import MLWE_PKE_Hash.

op r1_pk_encode (p : R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Algebra.vector) :
  R1_PKE_Codec_Semantics.publickey =
  (R1_PKE_Codec_Semantics.encode_vector p.`2,p.`1).
op r1_pk_decode (p : R1_PKE_Codec_Semantics.publickey) :
  R1_PKE_Codec_Semantics.bytes32 * R1_PKE_Algebra.vector =
  (p.`2,R1_PKE_Codec_Semantics.decode_vector p.`1).

lemma r1_pk_encodeK : cancel r1_pk_encode r1_pk_decode.
proof.
move=> [rho t].
rewrite /r1_pk_encode /r1_pk_decode /=.
by rewrite /R1_PKE_Codec_Semantics.decode_vector
  /R1_PKE_Codec_Semantics.encode_vector
  R1_VectorCodec.decode_vector_encode_vector.
qed.

lemma r1_sk_encodeK : cancel R1_PKE_Codec_Semantics.encode_vector
  R1_PKE_Codec_Semantics.decode_vector.
proof.
move=> s.
by rewrite /R1_PKE_Codec_Semantics.decode_vector
  /R1_PKE_Codec_Semantics.encode_vector
  R1_VectorCodec.decode_vector_encode_vector.
qed.

clone import MLWE_PKE_Hash as R1Hash with
  theory MLWE_.Matrix_ <- R1_PKE_Algebra.M6,
  op MLWE_.Matrix_.size <- 6,
  theory MLWE_.Matrix_.ZR <- R1_Ring.R1.PolyReduce.ComRingDflInv,
  type MLWE_.seed <- R1_PKE_Codec_Semantics.bytes32,
  type plaintext <- R1_PKE_Codec_Semantics.plaintext,
  type randomness <- R1_PKE_Codec_Semantics.randomness,
  type ciphertext <- R1_PKE_Codec_Semantics.ciphertext,
  type pkey <- R1_PKE_Codec_Semantics.publickey,
  type skey <- R1_PKE_Codec_Semantics.secretpke,
  op MLWE_.H <- R1_PKE_Codec_Semantics.matrix_from_rho,
  op prg_kg <- (fun d =>
    let (rho,sigma) = R1_PKE_Codec_Semantics.kg_expand d in
    (rho, R1_PKE_Codec_Semantics.noise_vector sigma 0,
          R1_PKE_Codec_Semantics.noise_vector sigma 6)),
  op prg_enc <- (fun coins =>
    (R1_PKE_Codec_Semantics.noise_vector coins 0,
     R1_PKE_Codec_Semantics.noise_vector coins 6,
     R1_PKE_Codec_Semantics.noise_poly coins 12)),
  op m_encode <- R1_PKE_Codec_Semantics.message_poly,
  op m_decode <- R1_PKE_Codec_Semantics.recover_message,
  op pk_encode <- r1_pk_encode,
  op pk_decode <- r1_pk_decode,
  op sk_encode <- R1_PKE_Codec_Semantics.encode_vector,
  op sk_decode <- R1_PKE_Codec_Semantics.decode_vector,
  op c_encode <- (fun (uv : R1_PKE_Algebra.vector * R1_PKE_Algebra.poly) =>
    (R1_PKE_Codec_Semantics.encode_vector uv.`1,
     R1_PKE_Codec_Semantics.compress_v5 uv.`2)),
  op c_decode <- (fun (c : R1_PKE_Codec_Semantics.ciphertext) =>
    (R1_PKE_Codec_Semantics.decode_vector c.`1,
     R1_PKE_Codec_Semantics.decompress_v5 c.`2)),
  op MLWE_.dseed <- R1_Seeded_Correction.d32,
  op drand <- R1_Seeded_Correction.d32,
  op MLWE_.duni_R <- R1_Ring.R1.dpolyXnD1,
  op MLWE_.dshort_R <- R1_Seeded_Correction.dnoise_poly
  proof pk_encodeK by exact r1_pk_encodeK
  proof sk_encodeK by exact r1_sk_encodeK
  proof MLWE_.dseed_ll by exact R1_FO_Codec_Adapter.d32_ll
  proof MLWE_.duni_R_ll by exact R1_Ring.R1.dpolyXnD1_ll
  proof MLWE_.duni_R_fu by exact R1_Ring.R1.dpolyXnD1_full
  proof MLWE_.duni_R_uni by exact R1_Ring.R1.dpolyXnD1_uni
  proof MLWE_.dshort_R_ll by exact R1_Seeded_Correction.dnoise_poly_ll
  proof drand_ll by exact R1_FO_Codec_Adapter.d32_ll
  proof drand_uni by exact R1_FO_Codec_Adapter.d32_uni
  proof drand_fu by exact R1_FO_Codec_Adapter.d32_fu.

lemma source_loaded : true by trivial.

lemma r1_kg_eq (d : R1_PKE_Codec_Semantics.bytes32) :
  R1Hash.kg d = R1_PKE_Codec_Semantics.kg_total d.
proof.
rewrite /R1Hash.kg /R1_PKE_Codec_Semantics.kg_total
  /r1_pk_encode /R1_PKE_Algebra.key_t /R1_PKE_Algebra.pv_add
  /R1_PKE_Algebra.matvec.
case (R1_PKE_Codec_Semantics.kg_expand d) => rho sigma.
by rewrite /=.
qed.

lemma r1_enc_eq (coins : R1_PKE_Codec_Semantics.randomness)
  (pk : R1_PKE_Codec_Semantics.publickey)
  (m : R1_PKE_Codec_Semantics.plaintext) :
  R1Hash.enc coins pk m = R1_PKE_Codec_Semantics.enc_total coins pk m.
proof.
rewrite /R1Hash.enc /R1_PKE_Codec_Semantics.enc_total
  /r1_pk_decode /R1_PKE_Algebra.encrypt_u
  /R1_PKE_Algebra.encrypt_v /R1_PKE_Algebra.pv_add
  /R1_PKE_Algebra.matvec /R1_PKE_Algebra.dot
  /R1_PKE_Algebra.transpose /R1_Ring.add.
case pk => encoded_t rho.
by rewrite /= /R1Hash.MLWE_.(&+) /R1_Ring.add.
qed.

lemma r1_dec_eq (sk : R1_PKE_Codec_Semantics.secretpke)
  (ct : R1_PKE_Codec_Semantics.ciphertext) :
  R1Hash.dec sk ct = R1_PKE_Codec_Semantics.dec_total sk ct.
proof.
rewrite /R1Hash.dec /R1_PKE_Codec_Semantics.dec_total
  /R1_PKE_Codec_Semantics.decrypt_total /R1_PKE_Algebra.decrypt_raw
  /R1_PKE_Algebra.dot /R1_Ring.add /R1_Ring.neg.
case ct => encoded_u encoded_v.
by rewrite /=; smt().
qed.

print R1Hash.main_theorem.
