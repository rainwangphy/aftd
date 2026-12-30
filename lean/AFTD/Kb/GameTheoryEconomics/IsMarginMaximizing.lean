import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsPermissiblePrices
import AFTD.Kb.GameTheoryEconomics.TotalMargin

/-!
# is_margin_maximizing

Topic: fair_division   Node: 814b58c07148

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 2.2, p. 3

A pair (A, p) of a partial allocation and permissible price vector maximizes the total margin at ratio ρ if its total margin is at least that of every other partial allocation and permissible price vector.
-/

/-- A partial allocation and permissible price vector jointly maximize total margin. -/
def is_margin_maximizing {M N : Type} [Fintype M] [DecidableEq M] [Fintype N]
    (v : N → Finset M → ℝ) (b : N → ℝ) (ρ : ℝ)
    (A : N → Finset M) (p : M → ℝ) : Prop :=
  is_partial_allocation A ∧
  is_permissible_prices b A p ∧
  ∀ (A' : N → Finset M) (p' : M → ℝ),
    is_partial_allocation A' →
    is_permissible_prices b A' p' →
    total_margin v b ρ A' p' ≤ total_margin v b ρ A p
