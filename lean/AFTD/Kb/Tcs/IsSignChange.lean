import AFTD.Prelude

/-!
# is_sign_change

Topic: combinatorics   Node: dcf0294794a4

Provenance: formalization of a published result. Source: arXiv:2612.29309 Sec. 12

A pair of indices n₁ < n₂ is a sign change of a sequence f : ℕ → ℝ if f(n₁) and f(n₂) have opposite signs (f(n₁) * f(n₂) < 0) and f(m) = 0 for all n₁ < m < n₂.
-/

/-- A sign change of a sequence f : ℕ → ℝ is a pair n₁ < n₂ where f n₁ * f n₂ < 0 and f vanishes strictly between them. -/
def is_sign_change (f : ℕ → ℝ) (n₁ n₂ : ℕ) : Prop := n₁ < n₂ ∧ f n₁ * f n₂ < 0 ∧ ∀ m, n₁ < m → m < n₂ → f m = 0
