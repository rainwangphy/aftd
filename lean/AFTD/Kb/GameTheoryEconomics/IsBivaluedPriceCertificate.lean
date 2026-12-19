import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# is_bivalued_price_certificate

Topic: fair_division   Node: 65d76b2a195e

Provenance: formalization of a published result. Source: arXiv:2612.28336

A price vector p on m goods is a bivalued price certificate for an owned bundle X, a target approximation factor c, and an (n-1)-partition C of the complement of X if p is nonnegative, constant on value classes of u, satisfies p(X) < 1, p(C_j) ≤ 1 for every part C_j, and p(Y) ≥ 1 for every bundle Y with v(X) < c * v(Y).
-/

/-- A price certificate ensures an owned bundle and complement partition satisfy the groupwise MMS guarantee at factor c. -/
def is_bivalued_price_certificate {m n : ℕ} (u : Fin m → ℝ) (X : Finset (Fin m)) (c : ℝ)
    (C : Fin (n - 1) → Finset (Fin m)) (p : Fin m → ℝ) : Prop :=
  (∀ g, 0 ≤ p g) ∧
  (∀ g₁ g₂, u g₁ = u g₂ → p g₁ = p g₂) ∧
  additive_valuation p X < 1 ∧
  (∀ j : Fin (n - 1), additive_valuation p (C j) ≤ 1) ∧
  ∀ Y : Finset (Fin m), additive_valuation u X < c * additive_valuation u Y → 1 ≤ additive_valuation p Y
