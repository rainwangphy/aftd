import AFTD.Prelude

/-!
# cayley_cut_weight

Topic: algorithms   Node: 3661e29d5031

Provenance: formalization of a published result. Source: scout/2612-47002-one-tree-for-all-cuts-tight-bounds-and-polynomial-time-cons.md:6190

Given a finite additive abelian group G with decidable equality, a weight function w : G → ℚ, and a finset S : Finset G, cayley_cut_weight w S is defined as the rational sum over all u ∈ S and all v ∈ Finset.univ \ S of w (u - v).
-/

/-- The cut capacity of a set S in a Cayley graph on G with symmetric edge weights w. -/
def cayley_cut_weight {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (w : G → ℚ) (S : Finset G) : ℚ := ∑ u ∈ S, ∑ v ∈ (Finset.univ \ S), w (u - v)
