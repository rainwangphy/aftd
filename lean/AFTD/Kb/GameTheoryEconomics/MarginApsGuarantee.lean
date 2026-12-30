import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsXos
import AFTD.Kb.GameTheoryEconomics.AnypriceShare
import AFTD.Kb.GameTheoryEconomics.IsMarginMaximizing

/-!
# margin_aps_guarantee

Topic: fair_division   Node: 9b479adcbf9e

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 1, Theorem 1

The margin-APS guarantee property holds for ratio ρ if for all finite types of items M with decidable equality and finite types of agents N, all strictly positive agent entitlements b : N → ℝ with ∑ i, b i = 1, and all XOS valuation profiles v : N → Finset M → ℝ, every partial allocation and permissible price vector pair (A, p) that is margin-maximizing at ratio ρ gives each agent i a bundle of value at least ρ times her AnyPrice share.
-/

/-- Every total-margin maximizing partial allocation and permissible price pair guarantees each agent rho times her AnyPrice share. -/
def margin_aps_guarantee (ρ : ℝ) : Prop :=
  ∀ {M N : Type} [Fintype M] [DecidableEq M] [Fintype N],
    ∀ (b : N → ℝ) (_ : ∀ i, 0 < b i) (_ : ∑ i, b i = 1)
      (v : N → Finset M → ℝ) (_ : ∀ i, is_xos (v i))
      (A : N → Finset M) (p : M → ℝ),
      is_margin_maximizing v b ρ A p →
      ∀ i, ρ * anyprice_share (v i) (b i) ≤ v i (A i)
