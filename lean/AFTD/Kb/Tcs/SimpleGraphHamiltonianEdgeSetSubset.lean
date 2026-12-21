import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsHamiltonianCycleEdgeSet

/-!
# simple_graph_hamiltonian_edge_set_subset

Topic: graphs   Node: d325b355cd92

Provenance: helper lemma. Step in the proof of arXiv:2612.25268, Proposition 3 (PR-2927).

Every undirected edge in a Hamilton cycle edge set of G belongs to the edge set of G.
-/

theorem simple_graph_hamiltonian_edge_set_subset {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {S : Set (Sym2 V)}
    (hs : simple_graph_is_hamiltonian_cycle_edge_set G S) : S ⊆ G.edgeSet := by
  obtain ⟨x,p,_,rfl⟩ := hs
  exact p.edges_subset_edgeSet
