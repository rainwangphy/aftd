import AFTD.Prelude

/-!
# is_k_indep

Topic: graphs   Node: cba8b336fe63

Provenance: formalization of a published result. Source: arXiv:2612.41282, Section 1

A subset s of vertices in a simple graph G is k-independent if for every vertex v ∈ s, the intersection of the neighbor set of v with s has cardinality at most k (using Set.encard).
-/

/-- A subset of vertices in a simple graph is k-independent if each vertex in the subset has at most k neighbors in the subset. -/
def is_k_indep {V : Type*} (G : SimpleGraph V) (k : ℕ) (s : Set V) : Prop := ∀ v ∈ s, (G.neighborSet v ∩ s).encard ≤ k
