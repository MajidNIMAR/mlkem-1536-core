(* Ideal seeded correction game for the exact R1 algebra and codecs.
   The noise laws below remain distribution interfaces until CBD(3)
   and the rational certificate are connected to them. *)
require import AllCore Distr DList List R1_PKE_Codec_Semantics
  R1_Sampler_Core R1_RingCodec.
from Jasmin require import JWord.
from JazzEC require import Array32 Array192 Array256.
from Spec require import MLKEMLib.

abbrev d32 = darray32 W8.dword.

op dbytes192 : W8.t Array192.t distr =
  dmap (dlist W8.dword 192) (Array192.of_list witness).
op poly_of_noise_bytes (b : W8.t Array192.t) : R1_Ring.poly =
  R1_RingCodec.of_coefficients
    (Array256.init (fun j => R1_Sampler_Core.cbd3_canonical b j)).
op dnoise_poly : R1_PKE_Algebra.poly distr =
  dmap dbytes192 poly_of_noise_bytes.
op dnoise_vector : R1_PKE_Algebra.vector distr =
  dmap (dlist dnoise_poly 6)
    (fun xs => R1_PKE_Algebra.M6.Vector.offunv
      (fun i => nth R1_Ring.zero xs i)).

lemma dbytes192_ll : is_lossless dbytes192.
proof.
rewrite /dbytes192.
apply dmap_ll.
apply dlist_ll.
exact W8.dword_ll.
qed.

lemma dnoise_poly_ll : is_lossless dnoise_poly.
proof. by rewrite /dnoise_poly; apply dmap_ll; apply dbytes192_ll. qed.

lemma dnoise_vector_ll : is_lossless dnoise_vector.
proof.
rewrite /dnoise_vector.
apply dmap_ll.
apply dlist_ll.
exact dnoise_poly_ll.
qed.

op correction_failure
  (rho : bytes32)
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly)
  (m : bytes32) : bool =
  let a = matrix_from_rho rho in
  let t = decode_vector (encode_vector (R1_PKE_Algebra.key_t a s e)) in
  let u = encode_vector (R1_PKE_Algebra.encrypt_u a r e1) in
  let v = compress_v5 (R1_PKE_Algebra.encrypt_v t r e2 (message_poly m)) in
  decrypt_total (encode_vector s) (u,v) <> m.

module IndependentCorr = {
  proc main() : bool * bool = {
    var rho, sigma, coins, m : bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    rho <$ d32;
    sigma <$ d32;
    coins <$ d32;
    m <$ d32;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return (sigma = coins, correction_failure rho s e r e1 e2 m);
  }
}.

module SeededCorr = {
  proc main() : bool * bool = {
    var rho, sigma, coins, m : bytes32;
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    rho <$ d32;
    sigma <$ d32;
    coins <$ d32;
    m <$ d32;
    s <$ dnoise_vector;
    e <$ dnoise_vector;
    r <$ dnoise_vector;
    e1 <$ dnoise_vector;
    e2 <$ dnoise_poly;
    return (sigma = coins,
      if sigma = coins
      then correction_failure rho s e s e e2 m
      else correction_failure rho s e r e1 e2 m);
  }
}.

lemma same_failure_without_seed_collision &m :
  Pr[SeededCorr.main() @ &m : res.`2 /\ !res.`1] =
  Pr[IndependentCorr.main() @ &m : res.`2 /\ !res.`1].
proof.
byequiv (: true ==>
  (res.`2 /\ !res.`1){1} <=> (res.`2 /\ !res.`1){2}) => //.
proc.
by auto => />; smt().
qed.

lemma seeded_failure_le_independent_plus_collision &m :
  Pr[SeededCorr.main() @ &m : res.`2] <=
  Pr[IndependentCorr.main() @ &m : res.`2] +
  Pr[SeededCorr.main() @ &m : res.`1].
proof.
have hsplit :
  Pr[SeededCorr.main() @ &m : res.`2] =
  Pr[SeededCorr.main() @ &m : res.`2 /\ res.`1] +
  Pr[SeededCorr.main() @ &m : res.`2 /\ !res.`1].
+ by rewrite Pr[mu_split res.`1] => /#.
have hcoll :
  Pr[SeededCorr.main() @ &m : res.`2 /\ res.`1] <=
  Pr[SeededCorr.main() @ &m : res.`1].
+ by rewrite Pr[mu_sub] => /#.
have hind :
  Pr[IndependentCorr.main() @ &m : res.`2 /\ !res.`1] <=
  Pr[IndependentCorr.main() @ &m : res.`2].
+ by rewrite Pr[mu_sub] => /#.
have hsame := same_failure_without_seed_collision &m.
by smt().
qed.

lemma seeded_certificate_transfer &m (bound : real) :
  Pr[IndependentCorr.main() @ &m : res.`2] <= bound =>
  Pr[SeededCorr.main() @ &m : res.`2] <=
    bound + Pr[SeededCorr.main() @ &m : res.`1].
proof.
move=> hcert.
have h := seeded_failure_le_independent_plus_collision &m.
by smt().
qed.
