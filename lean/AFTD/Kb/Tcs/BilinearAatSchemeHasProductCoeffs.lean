import AFTD.Prelude
import AFTD.Kb.Tcs.BilinearAATScheme

/-!
# bilinear_aat_scheme_has_product_coeffs

Topic: algebraic_complexity   Node: 59de61e0f5e9

Provenance: formalization of a published result. Source: arXiv:2612.24224 Theorem 3.1

A rational BilinearAATScheme s has product coefficients in {0, ±1, ±1/2} if all entries of s.u t i j, s.v t i j, and s.w t i j belong to {-1, -1/2, 0, 1/2, 1} for all t, i, j.
-/

/-- Product coefficients of a bilinear scheme for A Aᵀ lie in {0, ±1, ±1/2}. -/
def bilinear_aat_scheme_has_product_coeffs {b g q : ℕ}
    (s : BilinearAATScheme b g q ℚ) : Prop :=
  (∀ t i j, s.u t i j ∈ ({-1, -1/2, 0, 1/2, 1} : Set ℚ)) ∧
  (∀ t i j, s.v t i j ∈ ({-1, -1/2, 0, 1/2, 1} : Set ℚ)) ∧
  (∀ t i j, s.w t i j ∈ ({-1, -1/2, 0, 1/2, 1} : Set ℚ))
