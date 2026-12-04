import AFTD.Prelude

/-!
# polynomial_line_subspace

Topic: combinatorics   Node: 0d4e538b5c74

Provenance: formalization of a published result. Source: arXiv:2612.03583 Section 3

For an arbitrary field F, natural numbers k and r, and a polynomial g in Polynomial.degreeLT F (r + 1), polynomial_line_subspace k r g is the F-submodule of (Polynomial.degreeLT F k) × (Polynomial.degreeLT F (k + r)) consisting of pairs p = (p₁, p₂) whose underlying polynomials satisfy (p₂ : Polynomial F) = (p₁ : Polynomial F) * (g : Polynomial F).
-/

/-- The subspace U_g = {(f, fg) : f ∈ P_k} in P_k × P_{k+r} for g ∈ P_{r+1}. -/
def polynomial_line_subspace {F : Type*} [Field F] (k r : ℕ) (g : Polynomial.degreeLT F (r + 1)) :
    Submodule F ((Polynomial.degreeLT F k) × (Polynomial.degreeLT F (k + r))) where
  carrier := { p | (p.2 : Polynomial F) = (p.1 : Polynomial F) * (g : Polynomial F) }
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    dsimp at hx hy ⊢
    rw [hx, hy, add_mul]
  smul_mem' := by
    intro c x hx
    dsimp at hx ⊢
    rw [hx, smul_mul_assoc]
