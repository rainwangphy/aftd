import AFTD.Prelude

/-!
# is_internal_partition

Topic: graphs   Node: b621e390f4c3

Provenance: formalization of a published result. Source: arXiv:2612.27709, Section 1.1

Given a finite type V with decidable equality and a simple graph G on V with decidable adjacency, two finite subsets A, B : Finset V form an internal partition if A and B are disjoint, A ∪ B = Finset.univ, both A and B are nonempty, every vertex x ∈ A satisfies (G.neighborFinset x ∩ B).card ≤ (G.neighborFinset x ∩ A).card, and every vertex y ∈ B satisfies (G.neighborFinset y ∩ A).card ≤ (G.neighborFinset y ∩ B).card.
-/

/-- An internal partition divides the vertices of a graph into two nonempty classes so that each vertex has at least as many neighbors in its own class as in the other. -/
def is_internal_partition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop := Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.Nonempty ∧ B.Nonempty ∧
  (∀ x ∈ A, (G.neighborFinset x ∩ B).card ≤ (G.neighborFinset x ∩ A).card) ∧
  (∀ y ∈ B, (G.neighborFinset y ∩ A).card ≤ (G.neighborFinset y ∩ B).card)
