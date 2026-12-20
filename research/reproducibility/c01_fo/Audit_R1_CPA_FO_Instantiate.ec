(* Audit of both induced CPA instantiations and their composition into the
   existing source-to-FO CCA inequality. All premises remain explicit. *)
require import AllCore R1_CPA_FO_Instantiate.

print R1_CPA_FO_Instantiate.cpa1_four_term_bound.
print R1_CPA_FO_Instantiate.cpa2_four_term_bound.
print R1_CPA_FO_Instantiate.source_fo_full_hash_bound.

lemma audit_loaded : true by trivial.
