import AFTD.Prelude

/-!
# anyprice_share

Topic: fair_division   Node: 620685bc3124

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 2.1, p. 2

The AnyPrice share of an agent with valuation v and entitlement b is the infimum over all nonnegative price vectors p summing to 1 of the maximum value of a bundle affordable at prices p within budget b.
-/

/-- The AnyPrice share of an agent with valuation v and entitlement b. -/
noncomputable def anyprice_share {M : Type} [Fintype M]
    (v : Finset M → ℝ) (b : ℝ) : ℝ :=
  ⨅ (p : M → ℝ) (_ : ∀ e, 0 ≤ p e) (_ : ∑ e, p e = 1),
    ⨆ (S : {S : Finset M // ∑ e ∈ S, p e ≤ b}), v S.val
