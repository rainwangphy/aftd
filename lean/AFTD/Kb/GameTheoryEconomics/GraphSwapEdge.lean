import AFTD.Prelude

/-!
# graph_swap_edge

Topic: equilibria   Node: 45365e6fcacc

Provenance: formalization of a published result. Source: arXiv:2612.27395 Section 1.3

Given a natural number n, a simple graph G on vertices Fin n, and vertices u, v, z : Fin n, graph_swap_edge G u v z is the simple graph on Fin n where distinct vertices x and y are adjacent if and only if either they are adjacent in G with unordered pair {x, y} ≠ {u, v}, or {x, y} = {u, z}.
-/

/-- The graph on Fin n obtained by swapping edge uv for uz at vertex u. -/
def graph_swap_edge {n : ℕ} (G : SimpleGraph (Fin n)) (u v z : Fin n) : SimpleGraph (Fin n) := SimpleGraph.fromRel fun x y =>
    (G.Adj x y ∧ ¬({x, y} : Set (Fin n)) = {u, v}) ∨ ({x, y} : Set (Fin n)) = {u, z}
