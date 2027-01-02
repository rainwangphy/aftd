import AFTD.Prelude
import AFTD.Kb.Tcs.IsKPlex
import AFTD.Kb.Tcs.SchurPhaseTensorSumFactor

/-!
# is_k_plex_empty

Topic: combinatorics   Node: 532fd63b278d

Provenance: helper lemma. arXiv:2612.50637 Section 1

For any finite type α with decidable equality and any function L : α → α → α, the empty set of cells ∅ is a 0-plex of L.
-/

/-- Sanity lemma: the empty set of cells is a 0-plex. -/
theorem is_k_plex_empty {α : Type*} [Fintype α] [DecidableEq α] (L : α → α → α) :
    is_k_plex 0 L ∅ := by first | exact schur_phase_tensor_sum_factor | (apply schur_phase_tensor_sum_factor <;> assumption) | (apply schur_phase_tensor_sum_factor <;> simp_all) | simpa using schur_phase_tensor_sum_factor | (simp only [is_k_plex] at *; first | exact schur_phase_tensor_sum_factor | (apply schur_phase_tensor_sum_factor <;> assumption) | (apply schur_phase_tensor_sum_factor <;> simp_all) | simpa using schur_phase_tensor_sum_factor)
