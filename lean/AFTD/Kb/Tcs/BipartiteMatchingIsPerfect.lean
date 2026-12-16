import AFTD.Prelude

/-!
# bipartite_matching_is_perfect

Topic: combinatorics   Node: 549f97f0edfb

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

A subgraph P of a bipartite graph G on U ⊕ V is a perfect matching if P ≤ G and every vertex in U ⊕ V has degree 1 in P (its neighbor set has cardinality 1).
-/

/-- A 1-factor (perfect matching) in a bipartite graph G on U ⊕ V. -/
def bipartite_matching_is_perfect {U V : Type*} (G P : SimpleGraph (U ⊕ V)) : Prop := P ≤ G ∧ ∀ x, (P.neighborSet x).ncard = 1
