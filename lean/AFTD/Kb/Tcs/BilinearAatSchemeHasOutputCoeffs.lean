import AFTD.Prelude
import AFTD.Kb.Tcs.BilinearAATScheme

/-!
# bilinear_aat_scheme_has_output_coeffs

Topic: algebraic_complexity   Node: 0f78e9413959

Provenance: formalization of a published result. Source: arXiv:2612.24224 Theorem 3.1

A rational BilinearAATScheme s has output coefficients in {0, ±1/4, ±1} if all values of s.α i j t, s.β i j t, and s.γ i j t belong to {-1, -1/4, 0, 1/4, 1} for all i, j, t.
-/

/-- Output reconstruction coefficients of a bilinear scheme for A Aᵀ lie in {0, ±1/4, ±1}. -/
def bilinear_aat_scheme_has_output_coeffs {b g q : ℕ}
    (s : BilinearAATScheme b g q ℚ) : Prop :=
  (∀ i j t, s.α i j t ∈ ({-1, -1/4, 0, 1/4, 1} : Set ℚ)) ∧
  (∀ i j t, s.β i j t ∈ ({-1, -1/4, 0, 1/4, 1} : Set ℚ)) ∧
  (∀ i j t, s.γ i j t ∈ ({-1, -1/4, 0, 1/4, 1} : Set ℚ))
