(* Exact mathematical R1 KEM control flow over the rank-six PKE/codec model.
   H, G and J retain declared interfaces. This is not a Rust equivalence or
   fixed-SHA3 security theorem. *)
require import AllCore R1_PKE_Codec_Semantics.

type expanded_key = secretpke * publickey * bytes32 * bytes32.

op hash_publickey : publickey -> bytes32.
op derive_g : plaintext -> bytes32 -> bytes32 * bytes32.
op reject_j : bytes32 -> ciphertext -> bytes32.

op honest_ek (d : bytes32) : publickey = (kg_total d).`1.
op honest_sk (d : bytes32) : secretpke = (kg_total d).`2.
op honest_dk (d z : bytes32) : expanded_key =
  (honest_sk d, honest_ek d, hash_publickey (honest_ek d), z).
op keygen (d z : bytes32) : publickey * expanded_key =
  (honest_ek d, honest_dk d z).

op encapsulate (ek : publickey) (m : plaintext) : ciphertext * bytes32 =
  let (k, coins) = derive_g m (hash_publickey ek) in
  (enc_total coins ek m, k).

op decapsulate (dk : expanded_key) (ct : ciphertext) : bytes32 =
  let m = decrypt_total dk.`1 ct in
  let (k, coins) = derive_g m dk.`3 in
  let candidate = enc_total coins dk.`2 m in
  if candidate = ct then k else reject_j dk.`4 ct.

(* The image predicate is over complete six-row serialized ciphertext u.
   It is a mathematical canonicality predicate, not an API import check. *)
op canonical_u (ct : ciphertext) : bool =
  exists (v : R1_PKE_Algebra.vector), ct.`1 = encode_vector v.

lemma honest_key_binding (d z : bytes32) :
  (honest_dk d z).`2 = honest_ek d /\
  (honest_dk d z).`3 = hash_publickey (honest_ek d) /\
  (honest_dk d z).`4 = z.
proof. by rewrite /honest_dk. qed.

lemma enc_u_canonical (coins : bytes32) (ek : publickey) (m : plaintext) :
  canonical_u (enc_total coins ek m).
proof.
rewrite /canonical_u /enc_total.
case ek => encoded_t rho /=.
exists (R1_PKE_Algebra.encrypt_u (matrix_from_rho rho)
          (noise_vector coins 0) (noise_vector coins 6)).
by [].
qed.

lemma noncanonical_u_rejects (dk : expanded_key) (ct : ciphertext) :
  ! canonical_u ct => decapsulate dk ct = reject_j dk.`4 ct.
proof.
move=> hbad.
rewrite /decapsulate.
by smt(enc_u_canonical).
qed.

lemma honest_roundtrip (d z : bytes32) (m : plaintext) :
  decrypt_total (honest_sk d)
    (enc_total (derive_g m (hash_publickey (honest_ek d))).`2
      (honest_ek d) m) = m =>
  decapsulate (honest_dk d z) ((encapsulate (honest_ek d) m).`1) =
    (encapsulate (honest_ek d) m).`2.
proof.
move=> hdec.
rewrite /decapsulate /encapsulate /honest_dk /=.
by smt().
qed.
