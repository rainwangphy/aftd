import AFTD.Prelude
import AFTD.Kb.Tcs.SameBitFactorEdgeForcesOuterColorsDistinct
import AFTD.Kb.Tcs.CycleMatchingLowColor
import AFTD.Kb.Tcs.CycleFactorHighColor

/-!
# op874_monochromatic_factor_pentagon_no_two_four_state

Topic: graphs   Node: 1442558725cd

Provenance: helper lemma. Maximum-cut obstruction for OP-874, https://arxiv.org/abs/2610.41950, Section 2.

A monochromatic factor five-cycle cannot occur in any compatible two-versus-four local state, because its five factor-edge colors would have to be distinct among four high colors.
-/

theorem op874_monochromatic_factor_pentagon_no_two_four_state
    (b : Fin 5 → Bool) (edge : Fin 5 → Fin 4) (h : Fin 5 → Fin 3 → Fin 6)
    (hproper : ∀ j, edge (j-1) ≠ edge j)
    (hinj : ∀ j, Function.Injective (h j))
    (havoid : ∀ j p, h j p ≠ cycle_matching_low_color (b j) ∧
      h j p ≠ cycle_factor_high_color (edge (j-1)) ∧
      h j p ≠ cycle_factor_high_color (edge j))
    (hstrong : ∀ i, h i 0 ≠ h (i+1) 1 ∧ h i 0 ≠ h (i+1) 2 ∧
      h i 2 ≠ h (i+1) 1 ∧ h i 2 ≠ h (i+1) 2)
    (hmono : ∀ i, b i = b 0) : False := by
  have h2 : ∀ i : Fin 5, edge (i - 1) ≠ edge (i + 1) := by
    intro i
    have hbit : b i = b (i + 1) := (hmono i).trans (hmono (i + 1)).symm
    exact same_bit_factor_edge_forces_outer_colors_distinct 5 b edge h i
      hproper hinj havoid (hstrong i) hbit
  have hinj_edge : Function.Injective edge := by
    intro x y hxy
    have e01 : edge 0 ≠ edge 1 := hproper 1
    have e12 : edge 1 ≠ edge 2 := hproper 2
    have e23 : edge 2 ≠ edge 3 := hproper 3
    have e34 : edge 3 ≠ edge 4 := hproper 4
    have e40 : edge 4 ≠ edge 0 := hproper 0
    have e41 : edge 4 ≠ edge 1 := h2 0
    have e02 : edge 0 ≠ edge 2 := h2 1
    have e13 : edge 1 ≠ edge 3 := h2 2
    have e24 : edge 2 ≠ edge 4 := h2 3
    have e30 : edge 3 ≠ edge 0 := h2 4
    fin_cases x <;> fin_cases y <;> (try rfl) <;> (
      dsimp at hxy
      try exact (e01 hxy).elim
      try exact (e01 hxy.symm).elim
      try exact (e12 hxy).elim
      try exact (e12 hxy.symm).elim
      try exact (e23 hxy).elim
      try exact (e23 hxy.symm).elim
      try exact (e34 hxy).elim
      try exact (e34 hxy.symm).elim
      try exact (e40 hxy).elim
      try exact (e40 hxy.symm).elim
      try exact (e41 hxy).elim
      try exact (e41 hxy.symm).elim
      try exact (e02 hxy).elim
      try exact (e02 hxy.symm).elim
      try exact (e13 hxy).elim
      try exact (e13 hxy.symm).elim
      try exact (e24 hxy).elim
      try exact (e24 hxy.symm).elim
      try exact (e30 hxy).elim
      try exact (e30 hxy.symm).elim
    )
  have hcard := Fintype.card_le_of_injective edge hinj_edge
  simp at hcard
