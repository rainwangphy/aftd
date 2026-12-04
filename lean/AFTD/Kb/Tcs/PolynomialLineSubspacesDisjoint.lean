import AFTD.Prelude
import AFTD.Kb.Tcs.PolynomialLineSubspace

/-!
# polynomial_line_subspaces_disjoint

Topic: combinatorics   Node: 33bb0d51ecd2

Provenance: helper lemma. arXiv:2612.03583 Proposition 3.1

For an arbitrary field F, natural numbers k and r, and distinct polynomials g ≠ g' in Polynomial.degreeLT F (r + 1), the submodules polynomial_line_subspace k r g and polynomial_line_subspace k r g' are disjoint (Disjoint).
-/

/-- Distinct polynomials g ≠ g' in P_{r+1} yield disjoint subspaces U_g and U_{g'}. -/
theorem polynomial_line_subspaces_disjoint
    {F : Type*} [Field F] (k r : ℕ)
    (g g' : Polynomial.degreeLT F (r + 1)) (hne : g ≠ g') :
    Disjoint (polynomial_line_subspace k r g) (polynomial_line_subspace k r g') := by
  rw [Submodule.disjoint_def]
  rintro ⟨a, b⟩ h1 h2
  simp only [polynomial_line_subspace, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
    Set.mem_ofPred_eq] at h1 h2
  -- h1 : (b : Polynomial F) = (a : Polynomial F) * g, h2 : (b : Polynomial F) = (a : Polynomial F) * g'
  have hsub : (g : Polynomial F) - (g' : Polynomial F) ≠ 0 := by
    intro h
    exact hne (Subtype.ext (sub_eq_zero.mp h))
  have h : (a : Polynomial F) * ((g : Polynomial F) - (g' : Polynomial F)) = 0 := by
    rw [mul_sub, ← h1, ← h2, sub_self]
  have ha : (a : Polynomial F) = 0 := by
    rcases mul_eq_zero.mp h with h' | h'
    · exact h'
    · exact absurd h' hsub
  have hb : (b : Polynomial F) = 0 := by
    rw [h1, ha, zero_mul]
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)
