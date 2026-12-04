import AFTD.Prelude

/-!
# FiniteBuyerDist

Topic: mechanism_design   Node: 4f95b082d985

Provenance: formalization of a published result. Source: arXiv:2612.03036, Section 2 and Appendix E

A structure parameterized by an arbitrary finite index type (ι : Type*) [Fintype ι], representing a discrete buyer distribution with valuation function v : ι → ℝ satisfying 0 ≤ v i for all i : ι, and probability weights w : ι → ℝ satisfying 0 ≤ w i for all i : ι and ∑ i, w i = 1.
-/

/-- A discrete buyer distribution parameterized by a finite type ι, with valuation function and probability weights. -/
structure FiniteBuyerDist (ι : Type*) [Fintype ι] where
  v : ι → ℝ
  w : ι → ℝ
  hv : ∀ i, 0 ≤ v i
  hw : ∀ i, 0 ≤ w i
  hsum : ∑ i, w i = 1
