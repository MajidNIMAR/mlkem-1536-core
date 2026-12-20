(* Separate, unsealed candidate. Shared A-free prechallenge state. *)
require import AllCore List.
require import R1_FO_Explicit R1_FO_KEM_Operations
  R1_FO_Prephase_Envelope R1_Eager_CCA_Direct.

module PreState = {
  var cstar : ciphertext option
  var sk : R1_FO_Explicit.R1_FO.KEMROM.skey
  var phase : bool

  module O = {
    proc dec(c : ciphertext) : sharedsecret option = {
      var k : sharedsecret option;
      k <- None;
      if (!phase \/ Some c <> cstar) {
        k <@ R1OracleKEM(R1E.FunRO).dec(sk,c);
      }
      return k;
    }
  }
}.

module FullPre(A : TwoStageAdv) = {
  module W = A(R1E.FunRO,PreState.O)

  proc main() : bool = {
    var pk : publickey;
    var k1 : sharedsecret;
    var ck0 : ciphertext * sharedsecret;
    var b, b' : bool;
    var s : prestate;

    R1E.FunRO.init();
    PreState.cstar <- None;
    PreState.phase <- false;
    (pk,PreState.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    k1 <$ R1_FO_Codec_Adapter.d32;
    b <$ {0,1};
    s <@ W.pre(pk);
    ck0 <@ R1OracleKEM(R1E.FunRO).enc(pk);
    PreState.cstar <- Some ck0.`1;
    PreState.phase <- true;
    b' <@ W.post(s,ck0.`1,if b then k1 else ck0.`2);
    return (b'=b);
  }
}.

module PostUnblockedPre(A : TwoStageAdv) = {
  module W = A(R1E.FunRO,PreState.O)

  proc main() : bool = {
    var pk : publickey;
    var k1 : sharedsecret;
    var ck0 : ciphertext * sharedsecret;
    var b, b' : bool;
    var s : prestate;

    R1E.FunRO.init();
    PreState.cstar <- None;
    PreState.phase <- false;
    (pk,PreState.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    k1 <$ R1_FO_Codec_Adapter.d32;
    b <$ {0,1};
    ck0 <@ R1OracleKEM(R1E.FunRO).enc(pk);
    s <@ W.pre(pk);
    PreState.cstar <- Some ck0.`1;
    PreState.phase <- true;
    b' <@ W.post(s,ck0.`1,if b then k1 else ck0.`2);
    return (b'=b);
  }
}.

module PostBlockedPre(A : TwoStageAdv) = {
  module W = PrephaseEnvelope(A,R1E.FunRO,
    R1_FO_Explicit.R1_FO.KEMROM.CCA(R1E.FunRO,R1OracleKEM,
      PrephaseEnvelope(A)).O).W

  proc main() : bool = {
    var pk : publickey;
    var pk2 : publickey;
    var k1 : sharedsecret;
    var k0 : sharedsecret;
    var ck0 : ciphertext * sharedsecret;
    var c0 : ciphertext;
    var b, b' : bool;
    var b0 : bool;
    var s : prestate;

    R1E.FunRO.init();
    R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar <- None;
    (pk,R1_FO_Explicit.R1_FO.KEMROM.CCA.sk) <@ R1OracleKEM(R1E.FunRO).kg();
    k1 <$ R1_FO_Codec_Adapter.d32;
    b <$ {0,1};
    ck0 <@ R1OracleKEM(R1E.FunRO).enc(pk);
    R1_FO_Explicit.R1_FO.KEMROM.CCA.cstar <- Some ck0.`1;
    pk2 <- pk;
    c0 <- ck0.`1;
    k0 <- if b then k1 else ck0.`2;
    s <@ PrephaseEnvelope(A,R1E.FunRO,
      R1_FO_Explicit.R1_FO.KEMROM.CCA(R1E.FunRO,R1OracleKEM,
        PrephaseEnvelope(A)).O).W.pre(pk2);
    b0 <@ PrephaseEnvelope(A,R1E.FunRO,
      R1_FO_Explicit.R1_FO.KEMROM.CCA(R1E.FunRO,R1OracleKEM,
        PrephaseEnvelope(A)).O).W.post(s,c0,k0);
    b' <- b0;
    return (b'=b);
  }
}.

section.
declare module B <: TwoStageAdv
  {-PreState,
   -R1E.FunRO,-R1OracleKEM,-R1_FO_Explicit.R1_FO.KEMROM.CCA,

   -R1_FO_Explicit.R1_FO.KEMROM.RO.RO,-R1_FO_Explicit.R1_FO.KEMROM.RO.FRO}.

lemma full_post_unblocked &m :
  Pr[FullPre(B).main() @ &m : res] =
  Pr[PostUnblockedPre(B).main() @ &m : res].
proof.
byequiv => //.
proc.
swap{1} 8-1.
by sim.
qed.

lemma source_post_blocked &m :
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(R1E.FunRO,R1OracleKEM,
    PrephaseEnvelope(B)).main() @ &m : res] =
  Pr[PostBlockedPre(B).main() @ &m : res].
proof.
byequiv => //.
proc.
inline *.
by sim.
qed.

lemma total_double_init &m :
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(R1E.FunRO,R1OracleKEM,
    PrephaseEnvelope(B)).main() @ &m : res] =
  Pr[R1_FO_Explicit.R1_FO.KEMROM.RO.MainD(DirectCCA(B),R1E.FunRO)
    .distinguish() @ &m : res].
proof.
byequiv => //.
proc.
inline {2} 2.
inline {2} 3.
inline {1} 1.
inline {2} 1.
inline {2} 3.
seq 0 1 : (={glob B}).
- rnd{2}; auto => />;
    smt(R1E.MUniFinFun.dfun_ll R1_FO_Codec_Adapter.d32_ll Distr.dprod_ll).
seq 1 2 : (={glob B, R1E.FunRO.f}).
- by rnd; wp; auto.
wp.
by sim.
qed.

lemma source_to_blocked &m :
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(R1_FO_Explicit.R1_FO.KEMROM.RO.RO,R1OracleKEM,
    PrephaseEnvelope(B)).main() @ &m : res] =
  Pr[PostBlockedPre(B).main() @ &m : res].
proof.
rewrite (cca_lazy_to_total_g B &m).
rewrite - (total_double_init &m).
by rewrite (source_post_blocked &m).
qed.

lemma full_source_gap_identity &m :
  Pr[FullPre(B).main() @ &m : res] -
  Pr[R1_FO_Explicit.R1_FO.KEMROM.CCA(
    R1_FO_Explicit.R1_FO.KEMROM.RO.RO,R1OracleKEM,
    PrephaseEnvelope(B)).main() @ &m : res] =
  Pr[PostUnblockedPre(B).main() @ &m : res] -
  Pr[PostBlockedPre(B).main() @ &m : res].
proof.
by rewrite (full_post_unblocked &m) (source_to_blocked &m).
qed.

end section.
