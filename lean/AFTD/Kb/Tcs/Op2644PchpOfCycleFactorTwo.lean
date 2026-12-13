import AFTD.Prelude
import AFTD.Kb.Tcs.HasBipartitePcCycleFactor
import AFTD.Kb.Tcs.HasBipartitePcHamiltonianPath

/-!
# op_2644_pchp_of_cycle_factor_two

Topic: graphs   Node: 9ee80efd5737

Provenance: helper lemma. arXiv:2611.38955, Question 16

In K_{2,2}, every edge-coloring admitting a properly colored cycle factor contains a properly colored Hamiltonian path.
-/

/-- The n = 2 case of Question 16 in arXiv:2611.38955: in K_{2,2}, any properly colored cycle factor yields a properly colored Hamiltonian path. -/
theorem op_2644_pchp_of_cycle_factor_two {Color : Type*} (c : Fin 2 → Fin 2 → Color)
    (h : has_bipartite_pc_cycle_factor c) : has_bipartite_pc_hamiltonian_path c := by
  rcases h with ⟨π₁, π₂, hne, h1, h2⟩
  have perm_cases : ∀ (π : Equiv.Perm (Fin 2)), π = 1 ∨ π = Equiv.swap 0 1 := by decide
  rcases perm_cases π₁ with rfl | rfl <;> rcases perm_cases π₂ with rfl | rfl
  · exfalso; exact hne 0 rfl
  · use 1, 1
    constructor
    · intro i
      fin_cases i
      have h2' := h2 0 1 (by decide)
      exact h2'
    · intro i
      fin_cases i
      have h1' := h1 1
      exact Ne.symm h1'
  · use 1, 1
    constructor
    · intro i
      fin_cases i
      have h2' := h2 1 0 (by decide)
      exact Ne.symm h2'
    · intro i
      fin_cases i
      have h1' := h1 1
      exact h1'
  · exfalso; exact hne 0 rfl
