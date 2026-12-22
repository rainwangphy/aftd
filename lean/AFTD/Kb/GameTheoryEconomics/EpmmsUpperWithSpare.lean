import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsEmptySlotRestores
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_upper_with_spare

Topic: fair_division   Node: aaf957511644

Provenance: helper lemma. OP-3130, arXiv:2612.06515, Section 6 and Appendix A. Compare arXiv:2612.28336, Sections 3 and 4.2.

A divider may freeze an empty slot and an arbitrary rejected bundle in addition to the low-valued slots while redrawing all higher slots to be acceptable to herself. The rejected frozen bundle is exempt from the value threshold.
-/

open Finset E3130

theorem epmms_upper_with_spare {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k g, 0 ≤ u k g) (x : Fin n → Goods m) (hx : part x)
    (k : Fin n) (F : Finset (Fin n)) (b e : Fin n) (bf : b ∈ F) (ef : e ∈ F)
    (be : b ≠ e) (emp : x e = ∅) (bad : ¬ takes u k (x b))
    (t : ℝ) (lo : ∀ j ∈ F, j ≠ b → worth (u k) (x j) ≤ t)
    (hi : ∀ j, j ∉ F → t ≤ worth (u k) (x j)) :
    ∃ y, part y ∧ (∀ j ∈ F, y j = x j) ∧ ∀ j, j ∉ F → takes u k (y j) := by
  obtain ⟨y,hy,fy,ty,sat⟩ := epmms_minimum_squares_divider _ (hu k) x hx F t hi
  refine ⟨y,hy,fy,fun j jf => ?_⟩
  apply epmms_empty_slot_restores u k (hu k) y hy j b e (by rintro rfl; contradiction)
    (by rintro rfl; contradiction) be ((fy _ ef).trans emp) (by rwa [fy _ bf])
  intro w wb
  by_cases wf : w ∈ F
  · apply epmms_ok_of_value _ _ _ _ (hy.1 _ _ (show j ≠ w by rintro rfl; contradiction))
    rw [fy _ wf]
    exact (lo _ wf wb).trans (ty _ jf)
  exact sat _ jf _ wf
