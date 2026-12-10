import AFTD.Prelude

/-!
# simple_graph_is_admissible

Topic: graphs   Node: 89b6d2937e8d

Provenance: formalization of a published result. Source: arXiv:2612.12817 Section 2

A finite simple graph G is admissible if it is connected, has minimum degree at least two, and is not a cycle graph (possesses at least one vertex of degree at least three).
-/

/-- An admissible graph is a connected simple graph with minimum degree at least 2 that is not a cycle (has a vertex of degree at least 3). -/
def simple_graph_is_admissible {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop := G.Connected ∧ (∀ v : V, 2 ≤ G.degree v) ∧ (∃ v : V, 3 ≤ G.degree v)
