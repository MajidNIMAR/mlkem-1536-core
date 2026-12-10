(*
   Private R1/FO type adapter. This is a theorem instantiation under inherited
   assumptions, not a proof of the concrete R1 implementation or fixed hashes.
   Source profile: KEM1536-DEV-Q7681-R1, q=7681, n=256, rank=6, CBD(3).
   The FO source proves a post-challenge CCA game in the random-oracle model.
*)
require import AllCore Distr DList List Ring StdOrder.
from Jasmin require import JWord.
from JazzEC require import Array32 Array160 Array416.
from Spec require import MLKEMLib.
require R1_Finite_Bytes32.
require R1_Enum_Card R1_Enum_Bound R1_Enum_Explicit.
require FO_MLKEM.

(* Exact byte widths of the serialized, fixed-length R1 objects. *)
type bytes32 = W8.t Array32.t.
type polybytes = W8.t Array416.t.
type polyvecbytes = polybytes * polybytes * polybytes * polybytes * polybytes * polybytes.
type publickey = polyvecbytes * bytes32.
type secretpke = polyvecbytes.
type ciphertext = polyvecbytes * W8.t Array160.t.
type plaintext = bytes32.
type randomness = bytes32.
type sharedsecret = bytes32.
type rejectseed = bytes32.

(* Independent uniform 32-byte seed; equations to the R1 algorithms remain
   separate proof obligations. The capped sampler is the intended total
   comparison PKE, not the unbounded SHAKE sampler in the Rust engine. *)
abbrev d32 = darray32 W8.dword.
op kg_capped : bytes32 -> publickey * secretpke.
op enc_capped : randomness -> publickey -> plaintext -> ciphertext.
op decrypt_capped : secretpke -> ciphertext -> plaintext.
op dec_capped (sk : secretpke) (c : ciphertext) : plaintext option =
  Some (decrypt_capped sk c).
op kg_distribution : (publickey * secretpke) distr = dmap d32 kg_capped.

(* These operators retain their precise domains; equality to the fixed
   SHA3/SHAKE programs is deliberately not assumed in EasyCrypt. *)
op hash_publickey : publickey -> bytes32.
op reject_key : rejectseed -> ciphertext -> sharedsecret.

(* Illustrative query budget; this is a model parameter, not a measured
   adversary resource or a concrete security estimate. *)
op cap_q : int = 65536.
op cap_Q : int = 6 * cap_q + 10.

(* This enumeration is explicitly defined by finite byte tuples; its full
   materialization is exponential and no prefix-access cost is proved here. *)

lemma d32_ll : is_lossless d32 by smt(darray32_ll W8.dword_ll).

lemma d32_fu : is_full d32.
rewrite /d32 /darray32 /is_full => x.
rewrite supp_dmap.
exists (to_list x).
rewrite to_listK /=.
rewrite supp_dlist 1:/# size_to_list /= allP => *.
by rewrite dword_fu.
qed.

lemma d32_uni : is_uniform d32.
rewrite /d32 /darray32.
apply dmap_uni_in_inj => x y xin yin;
1: by smt(supp_dlist_size Array32.of_listK).
have sizex : size x = 32 by have := supp_dlist_size W8.dword 32 =>/= /#.
have sizey : size y = 32 by have := supp_dlist_size W8.dword 32 =>/= /#.
rewrite !dlist1E // sizex /= sizey /=.
have -> : (fun (x0 : W8.t) => mu1 W8.dword x0) = fun _ => inv W8.modulus%r.
+ apply fun_ext => w.
  by rewrite !dword1E.
by rewrite !StdBigop.Bigreal.BRM.big_const !count_predT sizex sizey.
qed.

lemma kg_distribution_ll : is_lossless kg_distribution.
by rewrite /kg_distribution; apply dmap_ll; apply d32_ll.
qed.

(* The imported proof yields a typed instance of the *generic* FO theorem.
   Operators kg_capped/enc_capped/decrypt_capped and hash_publickey/reject_key
   are declarations, not checked equations for R1 or its Rust implementation.
   The remaining inherited axioms must be inspected after the clone. *)
clone import FO_MLKEM as R1_FO with
  type UU.TT.PKE.pkey <- publickey,
  type UU.TT.PKE.skey <- secretpke,
  type UU.TT.PKE.ciphertext <- ciphertext,
  type UU.TT.plaintext <- plaintext,
  type UU.TT.randomness <- randomness,
  type UU.key <- sharedsecret,
  type UU.PseudoRF.K <- rejectseed,
  type pkhash <- bytes32,
  op pkh <- hash_publickey,
  op UU.TT.kg <- kg_distribution,
  op UU.TT.enc <- enc_capped,
  op UU.TT.dec <- dec_capped,
  op UU.TT.randd <- d32,
  op UU.TT.dplaintext <- d32,
  op UU.TT.FinT.enum <- R1_Enum_Card.explicit32,
  op UU.dkey <- d32,
  op UU.PseudoRF.dK <- d32,
  op UU.PseudoRF.F <- reject_key,
  op UU.TT.qH <- 2 * cap_q + 1,
  op UU.TT.qV <- 0,
  op UU.TT.qP <- 0,
  op UU.TT.qHC <- 2 * cap_q + 2,
  op UU.qHT <- cap_q,
  op UU.qHU <- cap_q,
  op UU.qD <- cap_q,
  op qHK <- cap_q
  proof UU.TT.kg_ll by apply kg_distribution_ll
  proof UU.TT.randd_ll by apply d32_ll
  proof UU.TT.dplaintext_ll by apply d32_ll
  proof UU.TT.dplaintext_uni by apply d32_uni
  proof UU.TT.dplaintext_fu by apply d32_fu
  proof UU.TT.FinT.enum_spec by apply R1_Enum_Explicit.explicit32_enum_spec
  proof UU.dkey_ll by apply d32_ll
  proof UU.dkey_uni by apply d32_uni
  proof UU.dkey_fu by apply d32_fu
  proof UU.PseudoRF.dK_ll by apply d32_ll
  proof KEMROM.dkey_ll by apply d32_ll
  proof KEMROM.dkey_uni by apply d32_uni
  proof KEMROM.dkey_fu by apply d32_fu
  proof UU.TT.ge0_qH by (rewrite /cap_q; smt())
  proof UU.TT.ge0_qV by smt()
  proof UU.TT.ge0_qP by smt()
  proof UU.TT.ge0_qHC by (rewrite /cap_q; smt())
  proof UU.ge0_qHT by (rewrite /cap_q; smt())
  proof UU.ge0_qHU by (rewrite /cap_q; smt())
  proof UU.ge0_qD by (rewrite /cap_q; smt())
  proof ge0_qHK by (rewrite /cap_q; smt()).

lemma adapter_loaded : true by trivial.
