import AFTD.Prelude
import AFTD.Kb.Tcs.DigraphRestrict

/-!
# digraph_restrict_decidableRel

Topic: graphs   Node: 6ac8c4cbd5ce

Provenance: helper lemma. step towards directed_cycle_length_bound_from_min_indegree

Decidability of adjacency in a restricted digraph, inherited from the ambient digraph.
-/

/-- Adjacency in `digraph_restrict G S` is decidable whenever adjacency in G is. -/
instance digraph_restrict_decidableRel {V : Type*} (G : Digraph V) [DecidableRel G.Adj] (S : Finset V) :
    DecidableRel (digraph_restrict G S).Adj := fun u w => inferInstanceAs (Decidable (G.Adj (u : V) (w : V)))
