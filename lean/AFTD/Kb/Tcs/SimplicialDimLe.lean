import AFTD.Prelude

/-!
# simplicial_dim_le

Topic: combinatorics   Node: b220c563c7e9

Provenance: formalization of a published result. Source: arXiv:2612.13068, Section 2

For an abstract simplicial complex Y of type AbstractSimplicialComplex V and a natural number n, simplicial_dim_le Y n asserts that every face s of Y has cardinality at most n + 1.
-/

/-- An abstract simplicial complex Y has dimension at most n if every face of Y has cardinality at most n + 1. -/
def simplicial_dim_le {V : Type*} (Y : AbstractSimplicialComplex V) (n : ℕ) : Prop := ∀ s ∈ Y, s.card ≤ n + 1
