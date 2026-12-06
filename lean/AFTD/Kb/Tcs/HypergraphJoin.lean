import AFTD.Prelude

/-!
# hypergraph_join

Topic: combinatorics   Node: 76d14479c18f

Provenance: formalization of a published result. Source: arXiv:2612.05804 Section 2

Given types V and W with decidable equality, and two finite hypergraphs G : Finset (Finset V) and H : Finset (Finset W) represented as finsets of finite hyperedges, hypergraph_join G H is the hypergraph on the disjoint union V ⊕ W of type Finset (Finset (V ⊕ W)) consisting of all hyperedges (e.image Sum.inl) ∪ (f.image Sum.inr) for e ∈ G and f ∈ H.
-/

/-- The join of two finite hypergraphs on the disjoint union of their vertex types. -/
def hypergraph_join {V W : Type*} [DecidableEq V] [DecidableEq W] (G : Finset (Finset V)) (H : Finset (Finset W)) : Finset (Finset (V ⊕ W)) := G.biUnion fun e => H.image fun f => e.image Sum.inl ∪ f.image Sum.inr
