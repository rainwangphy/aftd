import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteCutEntropy
import AFTD.Kb.Physics.ExtractableGhzContent

/-!
# tripartite_state_profile

Topic: quantum_mechanics   Node: efec1948f88f

Provenance: helper lemma. step towards tripartite_stabilizer_graph_ensemble_exact_entropy_likelihood_rule

The 4-tuple profile (bipartite_cut_entropy L A, bipartite_cut_entropy L B, bipartite_cut_entropy L C, extractable_ghz_content L A B C) of a subspace L of (F_p^N)^2.
-/

/-- The 4-tuple of the three bipartite cut entropies and the extractable GHZ content of a subspace L. -/
noncomputable def tripartite_state_profile (p N : ℕ) [Fact p.Prime]
    (A B C : Finset (Fin N))
    (L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) :
    ℕ × ℕ × ℕ × ℕ := (bipartite_cut_entropy p N L A, bipartite_cut_entropy p N L B,
   bipartite_cut_entropy p N L C, extractable_ghz_content p N L A B C)
