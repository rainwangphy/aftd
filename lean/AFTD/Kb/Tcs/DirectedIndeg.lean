import AFTD.Prelude

/-!
# directed_indeg

Topic: graphs   Node: a334d389cb2e

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

The in-degree of a vertex v of G: the number of vertices u with an arc u → v.
-/

/-- The in-degree of v in G: the number of arcs u → v. -/
def directed_indeg {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ := (Finset.univ.filter fun u => G.Adj u v).card
