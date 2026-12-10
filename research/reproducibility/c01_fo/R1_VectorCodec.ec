(* Six-row canonical R1 polynomial-vector serializer. *)
require import AllCore R1_PKE_Algebra R1_RingCodec.
from Jasmin require import JWord.
from JazzEC require import Array416.

type polybytes = W8.t Array416.t.
type polyvecbytes = polybytes * polybytes * polybytes * polybytes * polybytes * polybytes.
type vector = R1_PKE_Algebra.vector.

op encode_vector (v : vector) : polyvecbytes =
  (R1_RingCodec.encode_poly (R1_PKE_Algebra.M6.Vector."_.[_]" v 0),
   R1_RingCodec.encode_poly (R1_PKE_Algebra.M6.Vector."_.[_]" v 1),
   R1_RingCodec.encode_poly (R1_PKE_Algebra.M6.Vector."_.[_]" v 2),
   R1_RingCodec.encode_poly (R1_PKE_Algebra.M6.Vector."_.[_]" v 3),
   R1_RingCodec.encode_poly (R1_PKE_Algebra.M6.Vector."_.[_]" v 4),
   R1_RingCodec.encode_poly (R1_PKE_Algebra.M6.Vector."_.[_]" v 5)).

op decode_vector (b : polyvecbytes) : vector =
  R1_PKE_Algebra.M6.Vector.offunv (fun i =>
    if i = 0 then R1_RingCodec.decode_poly b.`1 else
    if i = 1 then R1_RingCodec.decode_poly b.`2 else
    if i = 2 then R1_RingCodec.decode_poly b.`3 else
    if i = 3 then R1_RingCodec.decode_poly b.`4 else
    if i = 4 then R1_RingCodec.decode_poly b.`5 else
                  R1_RingCodec.decode_poly b.`6).

lemma decode_vector_encode_vector (v : vector) :
  decode_vector (encode_vector v) = v.
proof.
apply/R1_PKE_Algebra.M6.Vector.eq_vectorP => i hi.
rewrite /decode_vector /encode_vector.
rewrite R1_PKE_Algebra.M6.Vector.offunvE //.
by smt(R1_RingCodec.decode_poly_encode_poly).
qed.
