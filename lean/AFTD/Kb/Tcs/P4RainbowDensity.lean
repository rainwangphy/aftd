import AFTD.Prelude

/-!
# p4_rainbow_density

Topic: combinatorics   Node: d1e1205efd00

Provenance: formalization of a published result. Source: arXiv:2612.51107:264

The rainbow density of the path P_4 in a q-colour probability graphon W is the 4-fold integral over [0, 1]^4 of the sum over all pairwise distinct triples of colours c_0, c_1, c_2 in Fin q of W(x_0, x_1, c_0) * W(x_1, x_2, c_1) * W(x_2, x_3, c_2).
-/

/-- The rainbow density of the three-edge path P_4 in a q-colour probability graphon. -/
noncomputable def p4_rainbow_density {q : ℕ} (W : ℝ → ℝ → Fin q → ℝ) : ℝ := ∫ (x₀ : ℝ) (x₁ : ℝ) (x₂ : ℝ) (x₃ : ℝ) in Set.Icc 0 1,
    ∑ c₀ : Fin q, ∑ c₁ : Fin q, ∑ c₂ : Fin q,
      if c₀ ≠ c₁ ∧ c₁ ≠ c₂ ∧ c₀ ≠ c₂ then
        W x₀ x₁ c₀ * W x₁ x₂ c₁ * W x₂ x₃ c₂
      else 0
