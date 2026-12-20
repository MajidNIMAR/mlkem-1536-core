require import AllCore Distr DList List StdBigop DistrExtra
  R1_Convolution_Pairing R1_MGF_Zip R1_MGF_Signed_List.
from JazzEC require import Array256.

lemma signed_conv_as_sumz (a b : int Array256.t) (j : int) :
  R1_Convolution_Base.signed_conv a b j =
  sumz (mkseq (fun i =>
    (if i <= j then 1 else -1) * a.[i] *
    b.[R1_Convolution_Pairing.partner j i]) 256).
proof.
rewrite R1_Convolution_Pairing.signed_conv_partner.
by rewrite StdBigop.Bigint.sumzE /mkseq StdBigop.Bigint.BIA.big_map /(\o) /=.
qed.
