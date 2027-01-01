import AFTD.Prelude

/-!
# aps_share

Topic: fair_division   Node: 9709fdc07677

Provenance: formalization of a published result. Source: scout/2612-42896-approximate-aps-allocations-for-xos-valuations-by-maximizin.md:97

The AnyPrice share of an agent with valuation v and entitlement b is the infimum over all probability price vectors p on M (nonnegative prices summing to 1) of the maximum valuation of a bundle affordable under p within budget b.
-/

/-- AnyPrice share of an agent with valuation v and entitlement b over items M. -/
noncomputable def aps_share {M : Type} [Fintype M]
    (v : Finset M → ℝ) (b : ℝ) : ℝ :=
  ⨅ (p : {p : M → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}),
    ⨆ (S : {S : Finset M // ∑ e ∈ S, p.1 e ≤ b}), v S.1
