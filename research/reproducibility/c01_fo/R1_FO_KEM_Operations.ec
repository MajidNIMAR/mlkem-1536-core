(*
  R1-specific ROM game interface over the mathematical R1 PKE/codec model.
  The only differences from the generic FO scheme are the names of the
  declared public-key hash and rejection functions. No fixed SHA3/SHAKE,
  Rust equivalence, or native hardness statement is inferred here.
*)
require import AllCore R1_PKE_Codec_Semantics R1_FO_Codec_Adapter R1_KEM_Control.

module (R1OracleKEM : R1_FO.KEMROM.Scheme)
  (H : R1_FO.KEMROM.POracle) = {
  proc kg() : publickey * R1_FO.KEMROM.skey = {
    var pk : publickey;
    var sk : secretpke;
    var z : bytes32;
    (pk,sk) <$ R1_FO_Codec_Adapter.kg_distribution;
    z <$ d32;
    return (pk,((pk,sk),z));
  }

  proc enc(pk : publickey) : ciphertext * bytes32 = {
    var m : plaintext;
    var coins : bytes32;
    var c : ciphertext;
    var k : bytes32;
    m <$ d32;
    (k,coins) <@ H.get(m,R1_KEM_Control.hash_publickey pk);
    c <- enc_total coins pk m;
    return (c,k);
  }

  proc dec(sk : R1_FO.KEMROM.skey, c : ciphertext) : bytes32 option = {
    var m : plaintext;
    var c' : ciphertext;
    var ks : bytes32;
    var coins : bytes32;
    var kn : bytes32;
    m <- decrypt_total sk.`1.`2 c;
    (ks,coins) <@ H.get(m,R1_KEM_Control.hash_publickey sk.`1.`1);
    kn <- R1_KEM_Control.reject_j sk.`2 c;
    c' <- enc_total coins sk.`1.`1 m;
    return if c' = c then Some ks else Some kn;
  }
}.

section.

equiv fo_r1_kg :
  R1_FO.FO_K(R1_FO.KEMROM.RO.RO).kg ~
    R1OracleKEM(R1_FO.KEMROM.RO.RO).kg :
  true ==> ={res}.
proof. proc; inline *; by auto. qed.

equiv fo_r1_enc :
  R1_FO.FO_K(R1_FO.KEMROM.RO.RO).enc ~
    R1OracleKEM(R1_FO.KEMROM.RO.RO).enc :
  ={arg, glob R1_FO.KEMROM.RO.RO} /\ (forall (pk : publickey),
    R1_FO_Codec_Adapter.hash_publickey pk =
      R1_KEM_Control.hash_publickey pk) ==>
  ={res, glob R1_FO.KEMROM.RO.RO}.
proof.
proc.
inline *.
by auto => />; smt().
qed.

equiv fo_r1_dec :
  R1_FO.FO_K(R1_FO.KEMROM.RO.RO).dec ~
    R1OracleKEM(R1_FO.KEMROM.RO.RO).dec :
  ={arg, glob R1_FO.KEMROM.RO.RO} /\
  (forall (pk : publickey),
    R1_FO_Codec_Adapter.hash_publickey pk =
      R1_KEM_Control.hash_publickey pk) /\
  (forall (z : bytes32) (c : ciphertext),
    R1_FO_Codec_Adapter.reject_key z c =
      R1_KEM_Control.reject_j z c) ==>
  ={res, glob R1_FO.KEMROM.RO.RO}.
proof.
proc.
inline *.
by auto => />; smt().
qed.

end section.
