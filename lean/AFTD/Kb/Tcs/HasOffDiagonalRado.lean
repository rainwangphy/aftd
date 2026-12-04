import AFTD.Prelude

/-!
# has_off_diagonal_rado

Topic: combinatorics   Node: 8bff10792ce0

Provenance: formalization of a published result. Source: arXiv:2612.02949 Section 1 -- Off-diagonal Rado numbers for equations with unit fractions

For equations E1 and E2 on index types ι₁ and ι₂, has_off_diagonal_rado E1 E2 n asserts that for every 2-coloring χ : Finset.Icc 1 n → Bool, there exists either a solution x to E1 with all components in Finset.Icc 1 n colored false, or a solution y to E2 with all components in Finset.Icc 1 n colored true.
-/

/-- The off-diagonal Rado condition: every 2-coloring of {1, ..., n} contains a false-solution to E1 or a true-solution to E2. -/
def has_off_diagonal_rado {ι₁ ι₂ : Type*}
    (E1 : (ι₁ → ℕ) → Prop) (E2 : (ι₂ → ℕ) → Prop) (n : ℕ) : Prop :=
  ∀ χ : Finset.Icc 1 n → Bool,
    (∃ x : ι₁ → Finset.Icc 1 n, E1 (fun i => x i) ∧ ∀ i, χ (x i) = false) ∨
    (∃ y : ι₂ → Finset.Icc 1 n, E2 (fun i => y i) ∧ ∀ i, χ (y i) = true)
