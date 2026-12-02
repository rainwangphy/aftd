import AFTD.Prelude
import AFTD.Kb.Tcs.IsEvenInducedSubgraph

/-!
# f_even_edges

Topic: graphs   Node: 4edaf0647c6d

Provenance: formalization of a published result. Source: arXiv:2611.39564, Section 1

For a finite simple graph G with decidable adjacency on a finite vertex type V, f_even_edges G is the maximum number of edges in an even induced subgraph of G, defined as the supremum of the edge counts of G[S] over all vertex finsets S that induce an even subgraph.
-/

/-- The maximum number of edges in an even induced subgraph of a finite simple graph G. -/
noncomputable def f_even_edges {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  haveI : DecidablePred (fun S : Finset V => is_even_induced_subgraph G S) := Classical.decPred _
  Finset.sup (Finset.univ.filter (fun S : Finset V => is_even_induced_subgraph G S))
    (fun S => (G.induce (S : Set V)).edgeFinset.card)
