import AFTD.Prelude

/-!
# simple_graph_is_star_forest

Topic: graphs   Node: 91022fc8c2b3

Provenance: formalization of a published result. Source: arXiv:2612.50482

A simple graph is a star forest if it is acyclic and contains no simple path of length 3, meaning every connected component is a star graph.
-/

/-- A simple graph is a star forest if it is acyclic and contains no path of length 3. -/
def simple_graph_is_star_forest {V : Type*} (G : SimpleGraph V) : Prop := G.IsAcyclic ∧ ¬ ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = 3
