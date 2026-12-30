import AFTD.Prelude

/-!
# bundle_margin

Topic: fair_division   Node: 1b16a5b6cc7c

Provenance: formalization of a published result. Source: arXiv:2612.42896 Section 2.2, p. 3

The margin of bundle S under valuation v, target threshold, and price vector p is the real infimum of the set of prices ∑ e ∈ R, p e over all subsets R ⊆ S whose removal leaves a remaining bundle S \ R of value strictly less than the target.
-/

/-- The margin of a bundle is the infimum price of a removal set making the remaining bundle unacceptable. -/
noncomputable def bundle_margin {M : Type} [DecidableEq M]
    (v : Finset M → ℝ) (target : ℝ) (p : M → ℝ) (S : Finset M) : ℝ :=
  sInf {∑ e ∈ R, p e | (R : Finset M) (_ : R ⊆ S) (_ : v (S \ R) < target)}
