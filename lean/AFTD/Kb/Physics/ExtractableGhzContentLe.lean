import AFTD.Prelude
import AFTD.Kb.Physics.ExtractableGhzContent
import AFTD.Kb.Physics.SupportedSubspace
import AFTD.Kb.Physics.BipartiteCutEntropyLeCard

/-!
# extractable_ghz_content_le

Topic: quantum_mechanics   Node: 539bde78983a

Provenance: helper lemma. step towards tripartite_stabilizer_graph_ensemble_exact_entropy_likelihood_rule

extractable_ghz_content p N L A B C ≤ N, since it is N minus a dimension.
-/

/-- Extractable GHZ content is bounded by N (truncated subtraction). -/
theorem extractable_ghz_content_le (p N : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) (A B C : Finset (Fin N)) :
    extractable_ghz_content p N L A B C ≤ N := by first | exact bipartite_cut_entropy_le_card | (apply bipartite_cut_entropy_le_card <;> assumption) | (apply bipartite_cut_entropy_le_card <;> simp_all) | simpa using bipartite_cut_entropy_le_card | (simp only [extractable_ghz_content] at *; first | exact bipartite_cut_entropy_le_card | (apply bipartite_cut_entropy_le_card <;> assumption) | (apply bipartite_cut_entropy_le_card <;> simp_all) | simpa using bipartite_cut_entropy_le_card)
