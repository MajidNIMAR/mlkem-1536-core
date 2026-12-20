(* Ideal-byte probability comparison; no fixed-SHAKE distribution claim. *)
require import AllCore Distr DList List R1_Seeded_Correction
  R1_CBD_Bad_Transfer R1_Ideal_N_Bad_Law R1_Compression_Delta.
from Jasmin require import JWord.
from JazzEC require import Array192.

module ByteBadEta = {
  proc main() : bool = {
    var bs, be, br, be1 : W8.t Array192.t list;
    var be2 : W8.t Array192.t;
    bs <$ dlist R1_Seeded_Correction.dbytes192 6;
    be <$ dlist R1_Seeded_Correction.dbytes192 6;
    br <$ dlist R1_Seeded_Correction.dbytes192 6;
    be1 <$ dlist R1_Seeded_Correction.dbytes192 6;
    be2 <$ R1_Seeded_Correction.dbytes192;
    return R1_Ideal_N_Bad_Law.bad_eta
      (R1_CBD_Bad_Transfer.byte_vector_from_list bs)
      (R1_CBD_Bad_Transfer.byte_vector_from_list be)
      (R1_CBD_Bad_Transfer.byte_vector_from_list br)
      (R1_CBD_Bad_Transfer.byte_vector_from_list be1)
      (R1_Seeded_Correction.poly_of_noise_bytes be2);
  }
}.

module ByteBadSigned = {
  proc main() : bool = {
    var bs, be, br, be1 : W8.t Array192.t list;
    var be2 : W8.t Array192.t;
    bs <$ dlist R1_Seeded_Correction.dbytes192 6;
    be <$ dlist R1_Seeded_Correction.dbytes192 6;
    br <$ dlist R1_Seeded_Correction.dbytes192 6;
    be1 <$ dlist R1_Seeded_Correction.dbytes192 6;
    be2 <$ R1_Seeded_Correction.dbytes192;
    return R1_Compression_Delta.signed_bad
      (R1_CBD_Bad_Transfer.signed_noise_coeff_array
        (fun row => nth witness bs row)
        (fun row => nth witness be row)
        (fun row => nth witness br row)
        (fun row => nth witness be1 row) be2);
  }
}.

lemma byte_bad_eta_le_signed &m :
  Pr[ByteBadEta.main() @ &m : res] <=
  Pr[ByteBadSigned.main() @ &m : res].
proof.
byequiv (: true ==> res{1} => res{2}) => //.
proc.
wp.
do 5! rnd.
auto => />.
move=> bs _ be _ br _ be1 _ be2 _.
exact (R1_CBD_Bad_Transfer.byte_list_bad_implies_signed
  bs be br be1 be2).
qed.
