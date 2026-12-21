import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphContractEdge
import AFTD.Kb.Tcs.SimpleGraphIsHamiltonianCycleEdgeSet
import AFTD.Kb.Tcs.SimpleGraphContractHamiltonianEdge
import AFTD.Kb.Tcs.SimpleGraphHamiltonianDeleteIff

/-!
# simple_graph_short_cycle_good_edge

Topic: graphs   Node: 973f3a10c2d8

Provenance: helper lemma. Step in the proof of arXiv:2612.25268, Proposition 3 (PR-2927).

A finite Hamiltonian graph with minimum degree at least three and a cycle of length one less than its order has an edge whose deletion and contraction both leave Hamiltonian graphs.
-/

open HamPreserve SimpleGraph Walk

theorem simple_graph_short_cycle_good_edge {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hd : ∀ v, 3 ≤ G.degree v)
    (hg : G.IsHamiltonian) {x : V} {q : G.Walk x x} (hq : q.IsCycle)
    (hl : q.length = Fintype.card V - 1) :
    ∃ u v, G.Adj u v ∧ (G.deleteEdges {s(u,v)}).IsHamiltonian ∧
      (simple_graph_contract_edge G u v).IsHamiltonian := by
  have hn : 4 ≤ Fintype.card V := lt_of_le_of_lt (hd x) (degree_lt_card_verts x)
  have hlt : q.support.tail.toFinset.card < (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    apply lt_of_le_of_lt (List.toFinset_card_le _)
    rw [List.length_tail,length_support]
    omega
  obtain ⟨v,_,hv⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hm : ∀ y ∈ q.support, y ∈ {w | w ≠ v} := by
    rintro y hy (rfl : y=v)
    apply hv
    rw [List.mem_toFinset]
    rcases q.mem_support_iff.mp hy with rfl | h
    · exact end_mem_tail_support hq.not_nil
    · exact h
  obtain ⟨z,r,hr⟩ := hg (by omega)
  obtain ⟨p,hp,_⟩ := atVertex (G:=G) (S:=r.edgeSet) ⟨z,r,hr,rfl⟩ v
  obtain ⟨a,b,_,_,_,_,_,_,inc⟩ := splitCycle hp.isCycle
  have hsize : ({a,b} : Finset V).card < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_le_of_lt (Finset.card_le_two) (hd v)
  obtain ⟨u,hu,hne⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  refine ⟨u,v,((G.mem_neighborFinset _ _).mp hu).symm,?_,?_⟩
  · apply (simple_graph_hamiltonian_delete_iff (by omega : Fintype.card V ≠ 1) _).mpr
    refine ⟨p.edgeSet,⟨v,p,hp,rfl⟩,fun h => hne ?_⟩
    simpa using inc u h
  · let w := q.induce {w | w ≠ v} hm
    have hw : w.IsCycle := by
      apply IsCycle.of_map (f:=(Embedding.induce {w | w ≠ v} (G:=G)).toHom)
      simpa [w] using hq
    have wl : w.length = q.length := by
      rw [← length_map (Embedding.induce {w | w ≠ v} (G:=G)).toHom w]
      simp [w]
    intro _
    refine ⟨_,w.mapLe (induced_le G u v), isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
      ⟨hw.mapLe _,?_⟩⟩
    rw [length_mapLe,wl,hl,cardDel]
