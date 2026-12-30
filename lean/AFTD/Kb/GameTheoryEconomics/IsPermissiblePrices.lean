import AFTD.Prelude

/-!
# is_permissible_prices

Topic: fair_division   Node: bc3915d33434

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 2.2, p. 3

A price vector p : M → ℝ is permissible for a partial allocation A with agent entitlements b if p is nonnegative, the price of each agent's bundle is at most her entitlement (p(A_i) ≤ b_i), and every unallocated item has price zero.
-/

/-- A price vector is permissible if it is nonnegative, bounded by entitlements on bundles, and zero on unallocated items. -/
def is_permissible_prices {M N : Type}
    (b : N → ℝ) (A : N → Finset M) (p : M → ℝ) : Prop :=
  (∀ e, 0 ≤ p e) ∧
  (∀ i, ∑ e ∈ A i, p e ≤ b i) ∧
  (∀ e, (∀ i, e ∉ A i) → p e = 0)
