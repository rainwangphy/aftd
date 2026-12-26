import AFTD.Prelude

/-!
# perm_opposite_order_of_no_common_pair

Topic: combinatorics   Node: 5b5f416d988c

Provenance: helper lemma. arXiv:2612.40620 Lemma 2.1 proof

If a subset W of Fin m contains no pair of distinct elements x, y such that x precedes y in both α and β, then α and β have opposite orders on W.
-/

/-- A subset with no two elements having the same relative order in α and β has opposite orders. -/
theorem perm_opposite_order_of_no_common_pair {m : ℕ} (α β : Equiv.Perm (Fin m)) (W : Finset (Fin m))
    (h : ∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → x ≠ y → ¬(α.symm x < α.symm y ∧ β.symm x < β.symm y)) :
    ∀ ⦃x⦄, x ∈ W → ∀ ⦃y⦄, y ∈ W → x ≠ y → (α.symm x < α.symm y ↔ β.symm y < β.symm x) := by
  intro x hx y hy hxy
  have h_ne_α : α.symm x ≠ α.symm y := α.symm.injective.ne hxy
  have h_ne_β : β.symm x ≠ β.symm y := β.symm.injective.ne hxy
  constructor
  · intro hα
    have hβ_not : ¬(β.symm x < β.symm y) := fun hβ => h hx hy hxy ⟨hα, hβ⟩
    exact (lt_or_gt_of_ne h_ne_β).resolve_left hβ_not
  · intro hβ
    have hα_not : ¬(α.symm y < α.symm x) := fun hα => h hy hx hxy.symm ⟨hα, hβ⟩
    exact (lt_or_gt_of_ne h_ne_α).resolve_right hα_not
