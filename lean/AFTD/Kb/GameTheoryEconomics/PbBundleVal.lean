import AFTD.Prelude

/-!
# pb_bundle_val

Topic: fair_division   Node: e1207fd94641

Provenance: formalization of a published result. Source: arXiv:2612.48002 Section 2

The additive value of a bundle of goods B under valuation v is the sum of v(g) over all goods g in B.
-/

/-- Additive value of a bundle of goods under a valuation v. -/
def pb_bundle_val {G : Type*} [DecidableEq G] (v : G → ℝ) (B : Finset G) : ℝ := ∑ g ∈ B, v g
