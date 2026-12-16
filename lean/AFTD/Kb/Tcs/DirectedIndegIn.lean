import AFTD.Prelude

/-!
# directed_indeg_in

Topic: graphs   Node: 06d61bc998a2

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

The in-degree of a vertex u inside a vertex set S: the number of w ∈ S with an arc w → u.
-/

/-- The in-degree of u inside the vertex set S: the number of w ∈ S with an arc w → u. -/
def directed_indeg_in {V : Type*} (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) : ℕ := (S.filter fun w => G.Adj w u).card
