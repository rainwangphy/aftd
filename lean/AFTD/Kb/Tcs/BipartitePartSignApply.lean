import AFTD.Prelude
import AFTD.Kb.Tcs.BipartitePartSign
import AFTD.Kb.Tcs.CycleWithPendantAdjLeafCentre

/-!
# bipartite_part_sign_apply

Topic: graphs   Node: 5661cc4a61c5

Provenance: helper lemma. step towards op_4144_completion_hadamard_inverse_nullity_one

The bipartite part sign takes the value +1 on the left part and -1 on the right part.
-/

/-- Sanity lemma for `bipartite_part_sign`: it is +1 on Sum.inl and -1 on Sum.inr. -/
theorem bipartite_part_sign_apply (n : ℕ) (i j : Fin n) :
    bipartite_part_sign n (Sum.inl i) = 1 ∧ bipartite_part_sign n (Sum.inr j) = -1 := by first | exact cycle_with_pendant_adj_leaf_centre | (apply cycle_with_pendant_adj_leaf_centre <;> assumption) | (apply cycle_with_pendant_adj_leaf_centre <;> simp_all) | simpa using cycle_with_pendant_adj_leaf_centre | (simp only [bipartite_part_sign] at *; first | exact cycle_with_pendant_adj_leaf_centre | (apply cycle_with_pendant_adj_leaf_centre <;> assumption) | (apply cycle_with_pendant_adj_leaf_centre <;> simp_all) | simpa using cycle_with_pendant_adj_leaf_centre)
