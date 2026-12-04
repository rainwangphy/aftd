import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubtractionDiff
import AFTD.Kb.GameTheoryEconomics.SubtractionDiffDisjointIff

/-!
# subtraction_subset_compl_diff_of_disjoint

Topic: combinatorial_games   Node: d3f7bd0850a0

Provenance: helper lemma. arXiv:2612.03786, Section 2

For subsets W and S of Fin n → ℕ, if the sum W + S is disjoint from W, then S is a subset of the complement of subtraction_diff W W.
-/

open scoped Pointwise in
/-- Any subtraction set S satisfying Disjoint (W + S) W is a subset of (W - W)ᶜ. -/
theorem subtraction_subset_compl_diff_of_disjoint {n : ℕ} (W S : Set (Fin n → ℕ))
    (h : Disjoint (W + S) W) :
    S ⊆ (subtraction_diff W W)ᶜ := by
  rw [Set.subset_compl_iff_disjoint_right]
  rw [← subtraction_diff_disjoint_iff]
  simpa only [add_comm] using h
