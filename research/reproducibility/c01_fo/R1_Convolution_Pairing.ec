require import AllCore StdBigop R1_Convolution_Base.
from JazzEC require import Array256.

(* The right factor of a negacyclic coefficient is visited once for each
   left-factor index.  This is the deterministic part of the IID-product
   claim; probabilistic independence remains to be proved. *)
op partner (j i : int) : int =
  if i <= j then j - i else 256 + j - i.

lemma partner_range j i :
  0 <= j < 256 => 0 <= i < 256 => 0 <= partner j i < 256.
proof.
by rewrite /partner; smt().
qed.

lemma partner_injective j i1 i2 :
  0 <= j < 256 =>
  0 <= i1 < 256 => 0 <= i2 < 256 =>
  partner j i1 = partner j i2 => i1 = i2.
proof.
by rewrite /partner; smt().
qed.

lemma partner_involution j i :
  0 <= j < 256 => 0 <= i < 256 => partner j (partner j i) = i.
proof.
by rewrite /partner; smt().
qed.

lemma signed_conv_partner (a b : int Array256.t) j :
  R1_Convolution_Base.signed_conv a b j =
  StdBigop.Bigint.BIA.bigi predT (fun i =>
    (if i <= j then 1 else -1) * a.[i] * b.[partner j i]) 0 256.
proof.
rewrite /R1_Convolution_Base.signed_conv.
apply StdBigop.Bigint.BIA.eq_big_int => i _ /=.
by rewrite /partner; case: (i <= j) => //=; smt().
qed.
