import AFTD.Prelude

/-!
# bipartite_matching_is_alternating_cycle

Topic: combinatorics   Node: 0668a19684ef

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

A connected component C of the symmetric difference of two graphs P and Q on U ⊕ V is an alternating cycle (connected component of degree 2) if for every vertex v in C.supp, the neighbor set of v in symmDiff P Q has cardinality 2.
-/

/-- An alternating cycle in P ∆ Q is a connected component in which every vertex has degree 2. -/
def bipartite_matching_is_alternating_cycle {U V : Type*} (P Q : SimpleGraph (U ⊕ V))
    (C : (symmDiff P Q).ConnectedComponent) : Prop := ∀ v ∈ C.supp, ((symmDiff P Q).neighborSet v).ncard = 2
