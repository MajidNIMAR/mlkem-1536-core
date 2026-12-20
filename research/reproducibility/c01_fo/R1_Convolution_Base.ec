(* Exact algebraic bridge. No probability or cryptographic hardness claim. *)
require import AllCore IntDiv StdBigop List R1_Ring R1_RingCodec
  R1_PKE_Algebra R1_Noise_Only_Deterministic.
from JazzEC require import Array256.

op signed_at (a : int Array256.t) (i : int) : int =
  if 0 <= i < 256 then a.[i] else 0.

lemma of_coefficients_signed_at (a : int Array256.t) i :
  R1_Ring.R1.PolyReduce."_.[_]" (R1_RingCodec.of_coefficients a) i =
  R1_Ring.R1.Zp.inzmod (signed_at a i).
proof.
case: (0 <= i < 256) => [hi|hn].
+ by rewrite /signed_at hi R1_RingCodec.of_coefficientsE.
rewrite /signed_at hn /=.
case: (i < 0) => [hneg|hpos].
+ by rewrite R1_Ring.R1.PolyReduce.lt0_rcoeff //.
have hge : 256 <= i by smt().
by rewrite R1_Ring.R1.PolyReduce.gered_rcoeff //.
qed.

lemma coefficients_add_local (p q : R1_Ring.poly) i :
  0 <= i < 256 =>
  (R1_RingCodec.coefficients (R1_Ring.add p q)).[i] =
    ((R1_RingCodec.coefficients p).[i] +
     (R1_RingCodec.coefficients q).[i]) %% 7681.
proof.
move=> hi.
have hcoeff :
  R1_Ring.R1.Zp.asint
    (R1_Ring.R1.PolyReduce."_.[_]" (R1_Ring.add p q) i) =
  (R1_Ring.R1.Zp.asint (R1_Ring.R1.PolyReduce."_.[_]" p i) +
   R1_Ring.R1.Zp.asint (R1_Ring.R1.PolyReduce."_.[_]" q i)) %% 7681.
+ by rewrite /R1_Ring.add R1_Ring.R1.PolyReduce.rcoeffD
     R1_Ring.R1.Zp.addE.
rewrite /R1_RingCodec.coefficients !Array256.initiE //.
qed.

lemma coefficients_neg_local (p : R1_Ring.poly) i :
  0 <= i < 256 =>
  (R1_RingCodec.coefficients (R1_Ring.neg p)).[i] =
    (-(R1_RingCodec.coefficients p).[i]) %% 7681.
proof.
move=> hi.
rewrite /R1_RingCodec.coefficients !Array256.initiE // /=.
rewrite /R1_Ring.neg -R1_Ring.R1.PolyReduce.rcoeffN.
by rewrite R1_Ring.R1.Zp.oppE.
qed.

lemma coefficients_zero_local i :
  0 <= i < 256 =>
  (R1_RingCodec.coefficients R1_Ring.zero).[i] = 0.
proof.
move=> hi.
rewrite /R1_RingCodec.coefficients Array256.initiE //=.
by rewrite /R1_Ring.zero R1_Ring.R1.PolyReduce.rcoeff0
  R1_Ring.R1.Zp.zeroE.
qed.

lemma big_inzmod ['a] (P : 'a -> bool) (F : 'a -> int) (xs : 'a list) :
  R1_Ring.R1.Zp.inzmod (StdBigop.Bigint.BIA.big P F xs) =
  R1_Ring.R1.Zp.BigZMod.BAdd.big P
    (fun x => R1_Ring.R1.Zp.inzmod (F x)) xs.
proof.
elim: xs => [|x xs ih].
+ by rewrite StdBigop.Bigint.BIA.big_nil R1_Ring.R1.Zp.BigZMod.BAdd.big_nil.
rewrite StdBigop.Bigint.BIA.big_cons R1_Ring.R1.Zp.BigZMod.BAdd.big_cons.
by case: (P x) => //=; rewrite R1_Ring.R1.Zp.inzmodD ih.
qed.

op signed_product (a b : int Array256.t) (j : int) : int =
  StdBigop.Bigint.BIA.bigi predT (fun i =>
    signed_at a i * signed_at b (j - i) -
    signed_at a i * signed_at b (256 + j - i)) 0 256.

op signed_conv (a b : int Array256.t) (j : int) : int =
  StdBigop.Bigint.BIA.bigi predT (fun i =>
    if i <= j then a.[i] * b.[j - i]
    else -(a.[i] * b.[256 + j - i])) 0 256.

lemma signed_product_conv (a b : int Array256.t) j :
  0 <= j < 256 => signed_product a b j = signed_conv a b j.
proof.
move=> hj.
rewrite /signed_product /signed_conv.
apply: StdBigop.Bigint.BIA.eq_big_int => i hi /=.
rewrite /signed_at.
have hii : 0 <= i < 256 by smt().
rewrite hii /=.
case: (i <= j) => hij.
+ have hji : 0 <= j - i < 256 by smt().
  have hfar : !(0 <= 256 + j - i < 256) by smt().
  by rewrite hji hfar /=; smt().
have hneg : !(0 <= j - i < 256) by smt().
have hwrap : 0 <= 256 + j - i < 256 by smt().
by rewrite hneg hwrap /=; smt().
qed.

lemma product_signed_mod (a b : int Array256.t) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
     (R1_Ring.mul (R1_RingCodec.of_coefficients a)
                  (R1_RingCodec.of_coefficients b))).[j] =
  signed_product a b j %% 7681.
proof.
move=> hj.
rewrite /R1_RingCodec.coefficients Array256.initiE //=.
rewrite /R1_Ring.mul R1_Ring.R1.PolyReduce.rcoeffM //.
rewrite /signed_product.
rewrite -(R1_Ring.R1.Zp.inzmodK
  (StdBigop.Bigint.BIA.bigi predT (fun i =>
    signed_at a i * signed_at b (j - i) -
    signed_at a i * signed_at b (256 + j - i)) 0 256)).
rewrite big_inzmod.
apply: congr1.
apply: R1_Ring.R1.Zp.BigZMod.BAdd.eq_bigr => i _ /=.
rewrite !of_coefficients_signed_at.
by rewrite R1_Ring.R1.Zp.inzmodB !R1_Ring.R1.Zp.inzmodM.
qed.

lemma product_signed_conv_mod (a b : int Array256.t) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
     (R1_Ring.mul (R1_RingCodec.of_coefficients a)
                  (R1_RingCodec.of_coefficients b))).[j] =
  signed_conv a b j %% 7681.
proof.
move=> hj.
by rewrite product_signed_mod // signed_product_conv.
qed.

lemma coefficients_big_sum (F : int -> R1_Ring.poly) (xs : int list) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
    (R1_PKE_Algebra.M6.Big.BAdd.big predT F xs)).[j] =
  (StdBigop.Bigint.BIA.big predT
    (fun i => (R1_RingCodec.coefficients (F i)).[j]) xs) %% 7681.
proof.
move=> hj.
elim: xs => [|x xs ih].
+ rewrite R1_PKE_Algebra.M6.Big.BAdd.big_nil
    StdBigop.Bigint.BIA.big_nil.
  by rewrite coefficients_zero_local // mod0z.
rewrite R1_PKE_Algebra.M6.Big.BAdd.big_consT
  StdBigop.Bigint.BIA.big_consT.
rewrite coefficients_add_local // ih.
by rewrite modzDmr.
qed.

op signed_dot (x y : R1_PKE_Algebra.vector) (j : int) : int =
  StdBigop.Bigint.BIA.bigi predT (fun row =>
    signed_conv
      (R1_RingCodec.coefficients (R1_PKE_Algebra.M6.Vector."_.[_]" x row))
      (R1_RingCodec.coefficients (R1_PKE_Algebra.M6.Vector."_.[_]" y row)) j)
    0 6.

lemma big_mod_sum ['a] (P : 'a -> bool) (F : 'a -> int) (xs : 'a list) :
  (StdBigop.Bigint.BIA.big P (fun x => F x %% 7681) xs) %% 7681 =
  (StdBigop.Bigint.BIA.big P F xs) %% 7681.
proof.
elim: xs => [|x xs ih].
+ by rewrite !StdBigop.Bigint.BIA.big_nil.
rewrite !StdBigop.Bigint.BIA.big_cons.
case: (P x) => //=.
by smt(modzDml modzDmr).
qed.

lemma dot_signed_mod (x y : R1_PKE_Algebra.vector) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients (R1_PKE_Algebra.dot x y)).[j] =
  signed_dot x y j %% 7681.
proof.
move=> hj.
rewrite /R1_PKE_Algebra.dot /R1_PKE_Algebra.M6.Vector.dotp.
rewrite coefficients_big_sum //.
rewrite /signed_dot.
have hsum :
  StdBigop.Bigint.BIA.bigi predT (fun row =>
    (R1_RingCodec.coefficients
      (R1_Ring.mul
        (R1_PKE_Algebra.M6.Vector."_.[_]" x row)
        (R1_PKE_Algebra.M6.Vector."_.[_]" y row))).[j]) 0 6 =
  StdBigop.Bigint.BIA.bigi predT (fun row =>
    signed_conv
      (R1_RingCodec.coefficients (R1_PKE_Algebra.M6.Vector."_.[_]" x row))
      (R1_RingCodec.coefficients (R1_PKE_Algebra.M6.Vector."_.[_]" y row)) j
      %% 7681) 0 6.
+ apply: StdBigop.Bigint.BIA.eq_big_int => row hrow /=.
  have hrowlaw := product_signed_conv_mod
    (R1_RingCodec.coefficients
      (R1_PKE_Algebra.M6.Vector."_.[_]" x row))
    (R1_RingCodec.coefficients
      (R1_PKE_Algebra.M6.Vector."_.[_]" y row)) j hj.
  rewrite !R1_RingCodec.of_coefficientsK in hrowlaw.
  exact hrowlaw.
rewrite hsum.
by rewrite big_mod_sum.
qed.

op vector_of_coeff_arrays (a : int -> int Array256.t) :
  R1_PKE_Algebra.vector =
  R1_PKE_Algebra.M6.Vector.offunv
    (fun row => R1_RingCodec.of_coefficients (a row)).

op signed_dot_arrays (a b : int -> int Array256.t) (j : int) : int =
  StdBigop.Bigint.BIA.bigi predT
    (fun row => signed_conv (a row) (b row) j) 0 6.

lemma dot_arrays_signed_mod
  (a b : int -> int Array256.t) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients
    (R1_PKE_Algebra.dot
      (vector_of_coeff_arrays a) (vector_of_coeff_arrays b))).[j] =
  signed_dot_arrays a b j %% 7681.
proof.
move=> hj.
rewrite /R1_PKE_Algebra.dot /R1_PKE_Algebra.M6.Vector.dotp.
rewrite coefficients_big_sum //.
rewrite /signed_dot_arrays.
have hsum :
  StdBigop.Bigint.BIA.bigi predT (fun row =>
    (R1_RingCodec.coefficients
      (R1_Ring.mul
        (R1_PKE_Algebra.M6.Vector."_.[_]" (vector_of_coeff_arrays a) row)
        (R1_PKE_Algebra.M6.Vector."_.[_]" (vector_of_coeff_arrays b) row))).[j]) 0 6 =
  StdBigop.Bigint.BIA.bigi predT (fun row =>
    signed_conv (a row) (b row) j %% 7681) 0 6.
+ apply: StdBigop.Bigint.BIA.eq_big_int => row hrow /=.
  rewrite /vector_of_coeff_arrays
    !R1_PKE_Algebra.M6.Vector.offunvE //.
  exact (product_signed_conv_mod (a row) (b row) j hj).
rewrite hsum.
by rewrite big_mod_sum.
qed.

lemma coefficients_of_int_mod (a : int Array256.t) j :
  0 <= j < 256 =>
  (R1_RingCodec.coefficients (R1_RingCodec.of_coefficients a)).[j] =
  a.[j] %% 7681.
proof.
move=> hj.
rewrite /R1_RingCodec.coefficients Array256.initiE //=.
by rewrite R1_RingCodec.of_coefficientsE // R1_Ring.R1.Zp.inzmodK.
qed.

