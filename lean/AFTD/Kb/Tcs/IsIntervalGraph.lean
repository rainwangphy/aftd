import AFTD.Prelude

/-!
# is_interval_graph

Topic: online_algorithms   Node: 5f07d59349aa

Provenance: formalization of a published result. Source: arXiv:2612.35875, Section 1

A simple graph G on a vertex type V is an interval graph if there exists a family of nonempty order-connected subsets (intervals) of ℝ indexed by V such that two distinct vertices are adjacent if and only if their intervals intersect.
-/

/-- An interval graph is the intersection graph of a family of nonempty real intervals. -/
def is_interval_graph {V : Type*} (G : SimpleGraph V) : Prop := ∃ (I : V → Set ℝ), (∀ v, (I v).Nonempty ∧ (I v).OrdConnected) ∧
    ∀ u v, G.Adj u v ↔ u ≠ v ∧ (I u ∩ I v).Nonempty
