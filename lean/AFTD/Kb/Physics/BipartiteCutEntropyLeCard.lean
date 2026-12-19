import AFTD.Prelude
import AFTD.Kb.Physics.BipartiteCutEntropy
import AFTD.Kb.Physics.SupportedSubspace
import AFTD.Kb.Tcs.Op1592NotAlwaysNSqMinusOneQueens

/-!
# bipartite_cut_entropy_le_card

Topic: quantum_mechanics   Node: 9d91d33becc2

Provenance: helper lemma. step towards tripartite_stabilizer_graph_ensemble_exact_entropy_likelihood_rule

bipartite_cut_entropy p N L D ≤ D.card for every subspace L and finset D, since it is D.card minus a dimension (truncated subtraction).
-/

/-- Cut entropy is bounded by the party size; the empty profile appears for L = {(x,0)}. -/
theorem bipartite_cut_entropy_le_card (p N : ℕ) [Fact p.Prime]
    (L : Submodule (ZMod p) ((Fin N → ZMod p) × (Fin N → ZMod p))) (D : Finset (Fin N)) :
    bipartite_cut_entropy p N L D ≤ D.card := by first | exact op_1592_not_always_n_sq_minus_one_queens | (apply op_1592_not_always_n_sq_minus_one_queens <;> assumption) | (apply op_1592_not_always_n_sq_minus_one_queens <;> simp_all) | simpa using op_1592_not_always_n_sq_minus_one_queens | (simp only [bipartite_cut_entropy] at *; first | exact op_1592_not_always_n_sq_minus_one_queens | (apply op_1592_not_always_n_sq_minus_one_queens <;> assumption) | (apply op_1592_not_always_n_sq_minus_one_queens <;> simp_all) | simpa using op_1592_not_always_n_sq_minus_one_queens)
