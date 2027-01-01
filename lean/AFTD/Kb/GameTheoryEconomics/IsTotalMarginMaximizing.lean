import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalBundleMargin
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsPermissiblePrices

/-!
# is_total_margin_maximizing

Topic: fair_division   Node: 1f9c52b9f736

Provenance: formalization of a published result. Source: scout/2612-42896-approximate-aps-allocations-for-xos-valuations-by-maximizin.md:158

A partial allocation A and permissible price vector p maximize the total margin at ratio ρ if their total margin is at least that of every other partial allocation and permissible price vector.
-/

/-- Predicate for a partial allocation and permissible price vector maximizing total margin. -/
def is_total_margin_maximizing {M N : Type} [Fintype M] [DecidableEq M] [Fintype N]
    (v : N → Finset M → ℝ) (b : N → ℝ) (ρ : ℝ)
    (A : N → Finset M) (p : M → ℝ) : Prop :=
  is_partial_allocation A ∧
  is_permissible_prices b A p ∧
  ∀ (A' : N → Finset M) (p' : M → ℝ),
    is_partial_allocation A' →
    is_permissible_prices b A' p' →
    total_bundle_margin v b ρ A' p' ≤ total_bundle_margin v b ρ A p
