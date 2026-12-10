(*
  Typed candidate wrapper at the imported FO theorem's adversary interface.
  It schedules a prephase inside guess without passing challenge c/k to it.
  This file establishes no game equivalence and no query-budget preservation.
*)
require import AllCore R1_FO_Explicit.

type prestate.

module type TwoStageAdv
  (H : R1_FO.KEMROM.POracle, O : R1_FO.KEMROM.CCA_ORC) = {
  proc pre(pk : publickey) : prestate
  proc post(s : prestate, c : ciphertext, k : sharedsecret) : bool
}.

module (PrephaseEnvelope(A : TwoStageAdv) : R1_FO.KEMROM.CCA_ADV)
  (H : R1_FO.KEMROM.POracle, O : R1_FO.KEMROM.CCA_ORC) = {
  module W = A(H,O)

  proc guess(pk : publickey, c : ciphertext,
             k : sharedsecret) : bool = {
    var s : prestate;
    var b : bool;
    s <@ W.pre(pk);
    b <@ W.post(s,c,k);
    return b;
  }
}.
