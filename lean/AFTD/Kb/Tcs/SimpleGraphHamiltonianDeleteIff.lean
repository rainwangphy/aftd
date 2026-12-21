import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsHamiltonianCycleEdgeSet

/-!
# simple_graph_hamiltonian_delete_iff

Topic: graphs   Node: e27d6d304acd

Provenance: helper lemma. Step in the proof of arXiv:2612.25268, Proposition 3 (PR-2927).

For a finite graph of order different from one, deleting the unordered pair e preserves a Hamiltonian graph precisely when the original graph has a Hamilton cycle avoiding e.
-/

theorem simple_graph_hamiltonian_delete_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : Fintype.card V ≠ 1) (e : Sym2 V) :
    (G.deleteEdges {e}).IsHamiltonian ↔
      ∃ S, simple_graph_is_hamiltonian_cycle_edge_set G S ∧ e ∉ S := by
  constructor
  · intro hd
    obtain ⟨x,p,hp⟩ := hd hn
    let q := p.mapLe (SimpleGraph.deleteEdges_le {e})
    refine ⟨q.edgeSet, ⟨x,q,?_,rfl⟩, ?_⟩
    · exact SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨hp.isCycle.mapLe _, by simp [q,hp.length_eq]⟩
    · intro he
      rw [SimpleGraph.Walk.mem_edgeSet,SimpleGraph.Walk.edges_mapLe_eq_edges] at he
      have hs := p.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_deleteEdges] at hs
      exact hs.2 rfl
  · rintro ⟨_,⟨x,p,hp,rfl⟩,he⟩ _
    have hm : ∀ f ∈ p.edges, f ∉ ({e} : Set (Sym2 V)) := by
      rintro f hf (rfl : f=e)
      exact he hf
    refine ⟨x, p.toDeleteEdges {e} hm,
      SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨hp.isCycle.toDeleteEdges G _ hm, ?_⟩⟩
    unfold SimpleGraph.Walk.toDeleteEdges
    rw [SimpleGraph.Walk.length_transfer,hp.length_eq]
