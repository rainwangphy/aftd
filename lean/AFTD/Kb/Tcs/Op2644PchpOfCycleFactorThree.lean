import AFTD.Prelude
import AFTD.Kb.Tcs.HasBipartitePcCycleFactor
import AFTD.Kb.Tcs.HasBipartitePcHamiltonianPath

/-!
# op_2644_pchp_of_cycle_factor_three

Topic: graphs   Node: 3e1b973b49de

Provenance: helper lemma. arXiv:2611.38955, Question 16

In K_{3,3}, every edge-coloring admitting a properly colored cycle factor contains a properly colored Hamiltonian path.
-/

/-- The n = 3 case of Question 16 in arXiv:2611.38955: in K_{3,3}, any properly colored cycle factor yields a properly colored Hamiltonian path. -/
theorem op_2644_pchp_of_cycle_factor_three {Color : Type*} (c : Fin 3 → Fin 3 → Color)
    (h : has_bipartite_pc_cycle_factor c) : has_bipartite_pc_hamiltonian_path c := by
  rcases h with ⟨π₁, π₂, hne, h1, h2⟩
  have cycle_cases :
      (π₁ 0 = π₂ 1 ∧ π₁ 1 = π₂ 2 ∧ π₁ 2 = π₂ 0) ∨
      (π₁ 0 = π₂ 2 ∧ π₁ 2 = π₂ 1 ∧ π₁ 1 = π₂ 0) := by
    fin_cases π₁ <;> fin_cases π₂
    all_goals
      first
      | left; decide
      | right; decide
      | exfalso
        first
        | exact hne 0 rfl
        | exact hne 1 rfl
        | exact hne 2 rfl
  rcases cycle_cases with ⟨h01, h12, -⟩ | ⟨h02, h21, -⟩
  · use 1, π₁
    constructor
    · intro i
      fin_cases i
      · change c 0 (π₁ 0) ≠ c 1 (π₁ 0)
        have := h2 0 1 h01
        rw [← h01] at this
        exact this
      · change c 1 (π₁ 1) ≠ c 2 (π₁ 1)
        have := h2 1 2 h12
        rw [← h12] at this
        exact this
    · intro i
      fin_cases i
      · change c 1 (π₁ 0) ≠ c 1 (π₁ 1)
        have := h1 1
        rw [← h01] at this
        exact this.symm
      · change c 2 (π₁ 1) ≠ c 2 (π₁ 2)
        have := h1 2
        rw [← h12] at this
        exact this.symm
  · use Equiv.swap 1 2, π₁ * Equiv.swap 1 2
    constructor
    · intro i
      fin_cases i
      · change c 0 (π₁ 0) ≠ c 2 (π₁ 0)
        have := h2 0 2 h02
        rw [← h02] at this
        exact this
      · change c 2 (π₁ 2) ≠ c 1 (π₁ 2)
        have := h2 2 1 h21
        rw [← h21] at this
        exact this
    · intro i
      fin_cases i
      · change c 2 (π₁ 0) ≠ c 2 (π₁ 2)
        have := h1 2
        rw [← h02] at this
        exact this.symm
      · change c 1 (π₁ 2) ≠ c 1 (π₁ 1)
        have := h1 1
        rw [← h21] at this
        exact this.symm
