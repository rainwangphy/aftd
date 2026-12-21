import AFTD.Prelude
import AFTD.Kb.Tcs.IsDifferenceSet

/-!
# disjoint_three_singer_five

Topic: combinatorics   Node: c838a3d4992f

Provenance: helper lemma. arXiv:2612.23273 Question 3

There exist three pairwise disjoint Singer difference sets with parameters (31, 6, 1) in ZMod 31.
-/

lemma disjoint_three_singer_five_check (D : Finset (ZMod 31))
    (h : Fintype.card (ZMod 31) = 31 ∧ D.card = 6 ∧
      ∀ (g : ZMod 31), g ≠ 0 → (Finset.filter (fun p : ZMod 31 × ZMod 31 => p.1 - p.2 = g) (D ×ˢ D)).card = 1) :
    is_difference_set D 31 6 1 := by
  unfold is_difference_set
  refine ⟨h.1, h.2.1, ?_⟩
  intro g hg
  rw [@Finset.filter_congr_decidable (ZMod 31 × ZMod 31) (D ×ˢ D) (fun p => p.1 - p.2 = g) (fun a => Classical.propDecidable _)]
  exact h.2.2 g hg

/-- Existence of three pairwise disjoint Singer difference sets in ZMod 31 for q = 5. -/
theorem disjoint_three_singer_five :
    ∃ (D₁ D₂ D₃ : Finset (ZMod 31)),
      is_difference_set D₁ 31 6 1 ∧
      is_difference_set D₂ 31 6 1 ∧
      is_difference_set D₃ 31 6 1 ∧
      Disjoint D₁ D₂ ∧ Disjoint D₁ D₃ ∧ Disjoint D₂ D₃ := by
  refine ⟨{2, 8, 12, 17, 19, 20}, {0, 10, 11, 14, 16, 23}, {7, 15, 22, 24, 27, 28},
    disjoint_three_singer_five_check _ (by decide),
    disjoint_three_singer_five_check _ (by decide),
    disjoint_three_singer_five_check _ (by decide),
    by decide, by decide, by decide⟩
