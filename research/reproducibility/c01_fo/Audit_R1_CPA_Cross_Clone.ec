(* External audit of the full CPA game relation and the imported four-term
   hashed-PKE inequality for the exact R1 FO adapter. *)
require import AllCore R1_CPA_Cross_Clone.

print R1_CPA_Cross_Clone.kg_cross_clone.
print R1_CPA_Cross_Clone.enc_cross_clone.
print R1_CPA_Cross_Clone.dec_cross_clone.
print R1_CPA_Cross_Clone.cpa_cross_clone.
print R1_CPA_Cross_Clone.cpa_cross_clone_prob.
print R1_CPA_Cross_Clone.fo_r1_cpa_four_term_bound.

lemma audit_loaded : true by trivial.
