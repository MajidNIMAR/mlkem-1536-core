(* Parametric modular bridge toward the signed integer noise certificate.
   No assumption about a sampler or a failure probability is introduced. *)
require import AllCore IntDiv R1_Ring R1_RingCodec.
require import R1_Noise_Only_Deterministic.
from JazzEC require import Array256.

op center_mod (x : int) : int =
  if x <= 3840 then x else x - 7681.

lemma coefficients_neg (p : R1_Ring.poly) i :
  0 <= i < 256 =>
  (R1_RingCodec.coefficients (R1_Ring.neg p)).[i] =
    (-(R1_RingCodec.coefficients p).[i]) %% 7681.
proof.
move=> hi.
rewrite /R1_RingCodec.coefficients !Array256.initiE // /=.
rewrite /R1_Ring.neg -R1_Ring.R1.PolyReduce.rcoeffN.
by rewrite R1_Ring.R1.Zp.oppE.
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

lemma centered_signed_small b x :
  0 <= x < 7681 =>
  x = b %% 7681 =>
  -1799 <= b <= 1799 =>
  center_mod x = b.
proof.
rewrite /center_mod.
by smt(modz_small modzDr).
qed.

lemma center_mod_mod_small z :
  -1919 <= z <= 1919 => center_mod (z %% 7681) = z.
proof.
rewrite /center_mod.
by smt(modz_small modzDr).
qed.

lemma centered_add_radius x y :
  0 <= x < 7681 => 0 <= y < 7681 =>
  -1799 <= center_mod x <= 1799 =>
  -120 <= center_mod y <= 120 =>
  -1919 <= center_mod ((x + y) %% 7681) <= 1919.
proof.
move=> hx hy hcx hcy.
have hxm : center_mod x %% 7681 = x.
+ rewrite /center_mod.
  by smt(modz_small modzDr).
have hym : center_mod y %% 7681 = y.
+ rewrite /center_mod.
  by smt(modz_small modzDr).
have heq : (x+y) %% 7681 = (center_mod x + center_mod y) %% 7681
  by smt(modzDmr).
have hsum : -1919 <= center_mod x + center_mod y <= 1919 by smt().
by rewrite heq (center_mod_mod_small (center_mod x + center_mod y) hsum).
qed.

op signed_noise_congruent
  (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly) (b : int Array256.t) : bool =
  forall i, 0 <= i < 256 =>
    b.[i] %% 7681 =
      (R1_RingCodec.coefficients
        (noise_eta s e r e1 e2)).[i].

lemma signed_noise_radius (s e r e1 : R1_PKE_Algebra.vector)
  (e2 : R1_PKE_Algebra.poly) (b : int Array256.t) :
  signed_noise_congruent s e r e1 e2 b =>
  (forall i, 0 <= i < 256 => -1799 <= b.[i] <= 1799) =>
  forall i, 0 <= i < 256 =>
    -1799 <=
      center_mod ((R1_RingCodec.coefficients
        (noise_eta s e r e1 e2)).[i]) <= 1799.
proof.
move=> hcon hbound i hi.
have hr := R1_RingCodec.coefficients_canonical
  (noise_eta s e r e1 e2) i hi.
have hc := hcon i hi.
have hb := hbound i hi.
by smt(centered_signed_small).
qed.
