import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# disjoint_singer_difference_sets_two

Topic: combinatorics   Node: 9cc8a27be5b8

Provenance: formalization of a published result. Source: arXiv:2612.23273 Theorem 4.5

There exist two disjoint Singer difference sets with parameters (7, 3, 1) in ZMod 7.
-/

theorem disjoint_singer_difference_sets_two_check (D : Finset (ZMod 7))
    (h : Fintype.card (ZMod 7) = 7 ∧ D.card = 3 ∧ ∀ (g : ZMod 7), g ≠ 0 → {p ∈ D ×ˢ D | p.1 - p.2 = g}.card = 1) :
    is_difference_set D 7 3 1 := by
  refine ⟨h.1, h.2.1, fun g hg => ?_⟩
  rw [Finset.filter_congr_decidable (D ×ˢ D) (fun p => p.1 - p.2 = g) (fun a => Classical.propDecidable _)]
  exact h.2.2 g hg

/-- Jungnickel's theorem for q = 2: two disjoint planar difference sets in ZMod 7. -/
theorem disjoint_singer_difference_sets_two :
    ∃ (D₁ D₂ : Finset (ZMod 7)),
      is_difference_set D₁ 7 3 1 ∧
      is_difference_set D₂ 7 3 1 ∧
      Disjoint D₁ D₂ := by
  refine ⟨{0, 4, 6}, {2, 3, 5},
    disjoint_singer_difference_sets_two_check _ (by decide),
    disjoint_singer_difference_sets_two_check _ (by decide),
    by decide⟩
