(* Exact R1 quotient-ring coefficient view and 13-bit polynomial codec. *)
require import AllCore IntDiv List R1_Ring R1_ByteCodec.
from Jasmin require import JWord.
from JazzEC require import Array256 Array416.

type poly = R1_Ring.poly.

op coefficients (p : poly) : int Array256.t =
  Array256.init (fun i =>
    R1_Ring.R1.Zp.asint (R1_Ring.R1.PolyReduce."_.[_]" p i)).

op of_coefficients (a : int Array256.t) : poly =
  R1_Ring.R1.PolyReduce.polyLX
    (List.map R1_Ring.R1.Zp.inzmod (to_list a)).

op encode_poly (p : poly) : W8.t Array416.t =
  R1_ByteCodec.encode13 (coefficients p).
op decode_poly (a : W8.t Array416.t) : poly =
  of_coefficients (R1_ByteCodec.decode13 a).

lemma coefficients_canonical (p : poly) i :
  0 <= i < 256 => 0 <= (coefficients p).[i] < 7681.
proof.
move=> hi; rewrite /coefficients Array256.initiE //.
by apply R1_Ring.R1.Zp.rg_asint.
qed.

lemma of_coefficientsK (p : poly) :
  of_coefficients (coefficients p) = p.
proof.
apply/R1_Ring.R1.PolyReduce.polyXnD1_eqP => i hi.
rewrite /of_coefficients R1_Ring.R1.PolyReduce.polyLXE.
+ by rewrite size_map Array256.size_to_list /=.
have hi_list : 0 <= i < size (to_list (coefficients p))
  by rewrite Array256.size_to_list; smt().
rewrite (nth_map witness) 1:hi_list.
rewrite (Array256.get_to_list (coefficients p) i).
rewrite /coefficients Array256.initiE //.
by rewrite R1_Ring.R1.Zp.asintK.
qed.

lemma of_coefficientsE (a : int Array256.t) i :
  0 <= i < 256 =>
  R1_Ring.R1.PolyReduce."_.[_]" (of_coefficients a) i =
    R1_Ring.R1.Zp.inzmod a.[i].
proof.
move=> hi; rewrite /of_coefficients R1_Ring.R1.PolyReduce.polyLXE.
+ by rewrite size_map Array256.size_to_list /=.
have hi_list : 0 <= i < size (to_list a)
  by rewrite Array256.size_to_list; smt().
rewrite (nth_map witness) 1:hi_list.
by rewrite (Array256.get_to_list a i).
qed.

lemma coefficients_of_coefficients (a : int Array256.t) :
  (forall i, 0 <= i < 256 => 0 <= a.[i] < 7681) =>
  coefficients (of_coefficients a) = a.
proof.
move=> ha; apply Array256.tP => i hi.
have he := of_coefficientsE a i hi.
rewrite /coefficients Array256.initiE //.
by smt(of_coefficientsE R1_Ring.R1.Zp.inzmodK pmod_small).
qed.

lemma decode_poly_encode_poly (p : poly) :
  decode_poly (encode_poly p) = p.
proof.
rewrite /decode_poly /encode_poly.
have h : R1_ByteCodec.decode13 (R1_ByteCodec.encode13 (coefficients p)) =
         coefficients p.
+ apply/eq_sym/R1_ByteCodec.encode13_decode13_coefficients.
  by move=> i hi; apply coefficients_canonical.
by rewrite h of_coefficientsK.
qed.
