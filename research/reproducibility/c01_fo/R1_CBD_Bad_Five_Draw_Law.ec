(* Full five-draw ideal game to byte-game law; no fixed-SHAKE claim. *)
require import AllCore Distr DList List R1_Ideal_N_Bad_Law
  R1_CBD_Bad_Transfer R1_CBD_Bad_Probability.
from Jasmin require import JWord.
from JazzEC require import Array192.

module VectorSample = {
  proc direct() : R1_PKE_Algebra.vector = {
    var v : R1_PKE_Algebra.vector;
    v <$ R1_Seeded_Correction.dnoise_vector;
    return v;
  }
  proc bytes() : R1_PKE_Algebra.vector = {
    var bs : JWord.W8.t Array192.t list;
    bs <$ dlist R1_Seeded_Correction.dbytes192 6;
    return R1_CBD_Bad_Transfer.byte_vector_from_list bs;
  }
}.

lemma vector_direct_bytes :
  equiv [VectorSample.direct ~ VectorSample.bytes : true ==> ={res}].
proof.
bypr (res{1}) (res{2}) => // &m1 &m2 v.
have -> : Pr[VectorSample.direct() @ &m1 : res = v] =
  mu1 R1_Seeded_Correction.dnoise_vector v.
+ by byphoare (_: true ==> res = v) => //=; proc; rnd; auto.
rewrite R1_CBD_Bad_Transfer.dnoise_vector_as_six_bytes dmap1E eq_sym.
byphoare (_: true ==> res = v) => //=.
by proc; rnd; auto.
qed.

module ScalarSample = {
  proc direct() : R1_PKE_Algebra.poly = {
    var p : R1_PKE_Algebra.poly;
    p <$ R1_Seeded_Correction.dnoise_poly;
    return p;
  }
  proc bytes() : R1_PKE_Algebra.poly = {
    var b : JWord.W8.t Array192.t;
    b <$ R1_Seeded_Correction.dbytes192;
    return R1_Seeded_Correction.poly_of_noise_bytes b;
  }
}.

lemma scalar_direct_bytes :
  equiv [ScalarSample.direct ~ ScalarSample.bytes : true ==> ={res}].
proof.
bypr (res{1}) (res{2}) => // &m1 &m2 p.
have -> : Pr[ScalarSample.direct() @ &m1 : res = p] =
  mu1 R1_Seeded_Correction.dnoise_poly p.
+ by byphoare (_: true ==> res = p) => //=; proc; rnd; auto.
rewrite /R1_Seeded_Correction.dnoise_poly dmap1E eq_sym.
byphoare (_: true ==> res = p) => //=.
by proc; rnd; auto.
qed.

module BadDirectCalls = {
  proc main() : bool = {
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    s <@ VectorSample.direct();
    e <@ VectorSample.direct();
    r <@ VectorSample.direct();
    e1 <@ VectorSample.direct();
    e2 <@ ScalarSample.direct();
    return R1_Ideal_N_Bad_Law.bad_eta s e r e1 e2;
  }
}.

module BadByteCalls = {
  proc main() : bool = {
    var s, e, r, e1 : R1_PKE_Algebra.vector;
    var e2 : R1_PKE_Algebra.poly;
    s <@ VectorSample.bytes();
    e <@ VectorSample.bytes();
    r <@ VectorSample.bytes();
    e1 <@ VectorSample.bytes();
    e2 <@ ScalarSample.bytes();
    return R1_Ideal_N_Bad_Law.bad_eta s e r e1 e2;
  }
}.

lemma badalone_directcalls :
  equiv [R1_Ideal_N_Bad_Law.BadAlone.main ~ BadDirectCalls.main :
    true ==> ={res}].
proof.
proc; inline*; auto.
qed.

lemma bytecalls_byteeta :
  equiv [BadByteCalls.main ~ R1_CBD_Bad_Probability.ByteBadEta.main :
    true ==> ={res}].
proof.
proc; inline*; auto.
qed.

lemma bad_directcalls_bytecalls :
  equiv [BadDirectCalls.main ~ BadByteCalls.main :
    true ==> ={res}].
proof.
proc.
call scalar_direct_bytes.
call vector_direct_bytes.
call vector_direct_bytes.
call vector_direct_bytes.
call vector_direct_bytes.
auto.
qed.

lemma badalone_byteeta :
  equiv [R1_Ideal_N_Bad_Law.BadAlone.main ~
    R1_CBD_Bad_Probability.ByteBadEta.main : true ==> ={res}].
proof.
transitivity BadDirectCalls.main
  (true ==> ={res}) (true ==> ={res}) => //.
+ exact badalone_directcalls.
transitivity BadByteCalls.main
  (true ==> ={res}) (true ==> ={res}) => //.
+ exact bad_directcalls_bytecalls.
exact bytecalls_byteeta.
qed.

lemma badalone_eq_byte &m :
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] =
  Pr[R1_CBD_Bad_Probability.ByteBadEta.main() @ &m : res].
proof.
by byequiv badalone_byteeta.
qed.

lemma badalone_le_signed &m :
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <=
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res].
proof.
rewrite (badalone_eq_byte &m).
exact (R1_CBD_Bad_Probability.byte_bad_eta_le_signed &m).
qed.

lemma badalone_le_certified_tail &m (upper : real) :
  Pr[R1_CBD_Bad_Probability.ByteBadSigned.main() @ &m : res] <= upper =>
  Pr[R1_Ideal_N_Bad_Law.BadAlone.main() @ &m : res] <= upper.
proof.
move=> htail.
have h := badalone_le_signed &m.
by smt().
qed.
