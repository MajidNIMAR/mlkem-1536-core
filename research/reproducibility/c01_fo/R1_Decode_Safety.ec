(* Decoder safety under a pointwise centered-noise radius.  This is a
   deterministic statement about the mathematical R1 quotient ring and
   codecs, not a probability bound or an implementation theorem. *)
require import AllCore IntDiv R1_RingCodec R1_MessageCodec R1_Quantize.
from JazzEC require import Array256.

op centered_coeff (p : R1_Ring.poly) (i : int) : int =
  let x = (R1_RingCodec.coefficients p).[i] in
  if x <= 3840 then x else x - 7681.

lemma centered_coeff_mod (p : R1_Ring.poly) i :
  0 <= i < 256 =>
  centered_coeff p i %% 7681 = (R1_RingCodec.coefficients p).[i].
proof.
move=> hi.
have hr := R1_RingCodec.coefficients_canonical p i hi.
rewrite /centered_coeff.
by smt(modz_small modzDr).
qed.

lemma coefficients_add (p q : R1_Ring.poly) i :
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

lemma recover_under_centered_noise (m : R1_MessageCodec.plaintext)
  (err : R1_Ring.poly) :
  (forall i, 0 <= i < 256 =>
     -1919 <= centered_coeff err i <= 1919) =>
  R1_MessageCodec.recover_message
    (R1_Ring.add (R1_MessageCodec.message_poly m) err) = m.
proof.
move=> hsafe.
rewrite /R1_MessageCodec.recover_message.
have hbits :
  R1_MessageCodec.recovered_bits
    (R1_Ring.add (R1_MessageCodec.message_poly m) err) =
  R1_MessageCodec.message_bits m.
+ apply Array256.tP => i hi.
  rewrite R1_MessageCodec.recovered_bitsE //.
  have hb := R1_ByteCodec.decode1_bit_range m i hi.
  have hc := centered_coeff_mod err i hi.
  have ha := coefficients_add (R1_MessageCodec.message_poly m) err i hi.
  have hm := R1_MessageCodec.coefficients_message_poly m.
  have hme := R1_MessageCodec.message_coefficientsE m i hi.
  have hmod :
    (R1_Quantize.decompress1 (R1_MessageCodec.message_bits m).[i] +
     (R1_RingCodec.coefficients err).[i]) %% 7681 =
    (R1_Quantize.decompress1 (R1_MessageCodec.message_bits m).[i] +
     centered_coeff err i) %% 7681.
  + rewrite -hc.
    by rewrite modzDmr.
  have hcoeff :
    (R1_RingCodec.coefficients
      (R1_Ring.add (R1_MessageCodec.message_poly m) err)).[i] =
    (R1_Quantize.decompress1 (R1_MessageCodec.message_bits m).[i] +
     centered_coeff err i) %% 7681
    by smt().
  have hwin :
    R1_Quantize.compress1
      ((R1_Quantize.decompress1 (R1_MessageCodec.message_bits m).[i] +
        centered_coeff err i) %% 7681) =
    (R1_MessageCodec.message_bits m).[i]
    by apply R1_Quantize.bit_decision_window;
       [exact hb|exact (hsafe i hi)].
  by smt().
rewrite hbits /R1_MessageCodec.message_bits.
by apply R1_ByteCodec.decode1_encode1_bytes.
qed.
