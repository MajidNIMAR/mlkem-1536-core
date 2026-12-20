require import AllCore Distr DList List StdBigop StdOrder
  R1_Bad_Union R1_CBD_Bad_Probability
  R1_CBD_Bad_Transfer R1_Compression_Delta
  R1_Seeded_Correction.
from Jasmin require import JWord.
from JazzEC require import Array192 Array256.
import RealOrder Bigreal BRA.

module ByteSignedArray = {
  proc main() : int Array256.t = {
    var bs, be, br, be1 : W8.t Array192.t list;
    var be2 : W8.t Array192.t;
    bs <$ dlist R1_Seeded_Correction.dbytes192 6;
    be <$ dlist R1_Seeded_Correction.dbytes192 6;
    br <$ dlist R1_Seeded_Correction.dbytes192 6;
    be1 <$ dlist R1_Seeded_Correction.dbytes192 6;
    be2 <$ R1_Seeded_Correction.dbytes192;
    return R1_CBD_Bad_Transfer.signed_noise_coeff_array
      (fun row => nth witness bs row)
      (fun row => nth witness be row)
      (fun row => nth witness br row)
      (fun row => nth witness be1 row) be2;
  }
}.

op outside (a : int Array256.t) (i : int) : bool =
  a.[i] < -1799 \/ 1799 < a.[i].

lemma signed_bad_has (a : int Array256.t) :
  R1_Compression_Delta.signed_bad a =
  has (outside a) (List.Range.range 0 256).
proof.
rewrite /R1_Compression_Delta.signed_bad List.hasP.
by smt(List.Range.mem_range).
qed.

equiv signed_array_projection :
  ByteSignedArray.main ~ R1_CBD_Bad_Probability.ByteBadSigned.main :
  true ==> R1_Compression_Delta.signed_bad res{1} = res{2}.
proof.
proc.
do 5! rnd.
by auto => />.
qed.

lemma byte_bad_signed_union &m (tail : real) :
  (forall i, 0 <= i < 256 =>
    Pr[ByteSignedArray.main() @ &m : outside res i] <= tail) =>
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res] <=
    256%r * tail.
proof.
move=> per.
have hproj :
  Pr[ByteSignedArray.main() @ &m : R1_Compression_Delta.signed_bad res] =
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res].
+ by byequiv signed_array_projection.
rewrite -hproj.
have -> :
  Pr[ByteSignedArray.main() @ &m : R1_Compression_Delta.signed_bad res] =
  Pr[ByteSignedArray.main() @ &m :
      has (outside res) (List.Range.range 0 256)].
+ by rewrite Pr[mu_eq] // => &hr; rewrite signed_bad_has.
have hunion :
  Pr[ByteSignedArray.main() @ &m :
    has (outside res) (List.Range.range 0 256)] <=
  BRA.big predT
    (fun i => Pr[ByteSignedArray.main() @ &m : outside res i])
    (List.Range.range 0 256).
+ exact (R1_Bad_Union.generic_union ByteSignedArray &m outside
    (List.Range.range 0 256)).
have hsum :
  BRA.big predT
    (fun i => Pr[ByteSignedArray.main() @ &m : outside res i])
    (List.Range.range 0 256) <=
  BRA.big predT (fun i => tail) (List.Range.range 0 256).
+ by apply ler_sum_seq => i /List.Range.mem_range /per.
apply (ler_trans (BRA.big predT
  (fun i => Pr[ByteSignedArray.main() @ &m : outside res i])
  (List.Range.range 0 256))).
+ exact hunion.
rewrite Bigreal.sumr_const count_predT List.Range.size_range /= in hsum.
exact hsum.
qed.
