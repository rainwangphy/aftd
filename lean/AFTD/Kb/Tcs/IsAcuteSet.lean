import AFTD.Prelude

/-!
# IsAcuteSet

Topic: combinatorics   Node: 9b9fb2bae26b

Provenance: formalization of a published result. Source: arXiv:2612.04183 Section 1

A set S in a real inner product space is acute if every angle determined by three distinct points of S is acute, that is, the inner product ⟪x - y, z - y⟫ is strictly positive for all distinct x, y, z in S.
-/

/-- A set S in a real inner product space is acute if every angle determined by three distinct points in S is acute. -/
def IsAcuteSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set V) : Prop := ∀ ⦃x y z : V⦄, x ∈ S → y ∈ S → z ∈ S → x ≠ y → y ≠ z → x ≠ z → 0 < inner (𝕜 := ℝ) (x - y) (z - y)
