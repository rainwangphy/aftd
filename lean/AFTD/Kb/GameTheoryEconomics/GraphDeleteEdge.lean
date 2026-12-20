import AFTD.Prelude

/-!
# graph_delete_edge

Topic: equilibria   Node: 7460e72a3c21

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.3

Given a natural number n, a simple graph G on vertices Fin n, and vertices u, v : Fin n, graph_delete_edge G u v is the simple graph on Fin n where distinct vertices x and y are adjacent if and only if they are adjacent in G and the unordered pair {x, y} ≠ {u, v}.
-/

/-- The graph on Fin n obtained by deleting edge uv from G. -/
def graph_delete_edge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y => G.Adj x y ∧ ¬({x, y} : Set (Fin n)) = {u, v}
