import AFTD.Prelude

/-!
# simple_graph_is_isolate_free

Topic: combinatorics   Node: e28871bb6c91

Provenance: formalization of a published result. Source: arXiv:2612.02508 Section 1, Definition 1.1

A simple graph G is isolate-free if every vertex has at least one neighbor, i.e., has no isolated vertices.
-/

/-- A simple graph is isolate-free if every vertex has degree at least 1. -/
def simple_graph_is_isolate_free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v : V, ∃ w : V, G.Adj v w
