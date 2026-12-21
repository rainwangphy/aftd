import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphContractEdge
import AFTD.Kb.Tcs.SimpleGraphContractEdgeAdj
import AFTD.Kb.Tcs.SimpleGraphIsHamiltonianCycleEdgeSet
import AFTD.Kb.Tcs.Support

/-!
# simple_graph_contract_hamiltonian_edge

Topic: graphs   Node: ff253eb7dfa7

Provenance: helper lemma. Step in the proof of arXiv:2612.25268, Proposition 3 (PR-2927).

In a finite simple graph of order at least four, contracting any edge belonging to a Hamilton cycle gives a Hamiltonian graph.
-/

namespace HamPreserve
open SimpleGraph Walk
variable {V : Type*} {G : SimpleGraph V}

lemma splitCycle {v : V} {q : G.Walk v v} (hq : q.IsCycle) :
    ∃ a b, ∃ p : G.Walk a b, G.Adj v a ∧ G.Adj b v ∧ p.IsPath ∧ v ∉ p.support ∧
      p.length+2=q.length ∧ ∀ u, s(u,v) ∈ q.edges → u=a ∨ u=b := by
  cases q with
  | nil => simp at hq
  | cons ha q =>
    cases q with
    | nil => exact (ha.ne rfl).elim
    | cons hc r =>
      obtain ⟨b,p,hb,he⟩ := exists_cons_eq_concat hc r
      rw [he] at hq ⊢
      obtain ⟨hp,hn⟩ := (concat_isPath_iff hb).mp ((cons_isCycle_iff _ _).mp hq).1
      refine ⟨_,b,p,ha,hb,hp,hn,by simp,?_⟩
      intro u hu
      have hm : s(u,v) ∉ p.edges := fun h => hn (p.snd_mem_support_of_mem_edges h)
      simp only [edges_cons,edges_concat,List.mem_cons,List.concat_eq_append,List.mem_append,hm,false_or,
        Sym2.eq_iff] at hu
      grind

variable [DecidableEq V]

lemma atVertex {S : Set (Sym2 V)} (hs : simple_graph_is_hamiltonian_cycle_edge_set G S)
    (v : V) : ∃ p : G.Walk v v, p.IsHamiltonianCycle ∧ S = p.edgeSet := by
  obtain ⟨x,p,hp,rfl⟩ := hs
  have hv := hp.mem_support v
  refine ⟨p.rotate v hv, by simpa, ?_⟩
  ext e
  exact (p.rotate_edges v hv).perm.mem_iff.symm

lemma cardDel [Fintype V] (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  simp

omit [DecidableEq V] in
lemma induced_le (G : SimpleGraph V) (u v : V) :
    G.induce {x | x ≠ v} ≤ simple_graph_contract_edge G u v := by
  intro a b h
  exact (simple_graph_contract_edge_adj G u v a b).mpr ⟨h.ne,Or.inl h⟩

end HamPreserve
open HamPreserve SimpleGraph Walk

theorem simple_graph_contract_hamiltonian_edge {V : Type*} [DecidableEq V] [Fintype V]
    {G : SimpleGraph V} (hn : 4 ≤ Fintype.card V) {u v : V} {S : Set (Sym2 V)}
    (hs : simple_graph_is_hamiltonian_cycle_edge_set G S) (he : s(u,v) ∈ S) :
    (simple_graph_contract_edge G u v).IsHamiltonian := by
  obtain ⟨q,hq,rfl⟩ := atVertex hs v
  obtain ⟨a,b,p,ha,hb,hp,hv,hl,inc⟩ := splitCycle hq.isCycle
  rw [hq.length_eq] at hl
  have hab : b ≠ a := by
    rintro rfl
    have hz := length_eq_zero_iff.mpr (isPath_iff_nil.mp hp)
    omega
  have hh : ∀ x ∈ p.support, x ∈ {w | w ≠ v} := by
    rintro x hx (rfl : x = v)
    exact hv hx
  let r := p.induce {w | w ≠ v} hh
  have hr : r.IsPath := by
    apply IsPath.of_map (f:=(Embedding.induce {w | w ≠ v} (G:=G)).toHom)
    simpa [r] using hp
  have rl : r.length = p.length := by
    rw [← length_map (Embedding.induce {w | w ≠ v} (G:=G)).toHom r]
    simp [r]
  have close : (simple_graph_contract_edge G u v).Adj
      ⟨b,hh _ p.end_mem_support⟩ ⟨a,hh _ p.start_mem_support⟩ := by
    apply (simple_graph_contract_edge_adj ..).mpr
    refine ⟨fun h => hab (congrArg Subtype.val h), Or.inr ?_⟩
    rcases inc u he with e|e
    · exact Or.inr ⟨e.symm,hb.symm⟩
    · exact Or.inl ⟨e.symm,ha⟩
  intro _
  refine ⟨_,cons close (r.mapLe (induced_le G u v)),?_⟩
  rw [isHamiltonianCycle_iff_isCycle_and_length_eq,isCycle_iff_isPath_tail_and_le_length,
    length_cons, length_mapLe, rl, cardDel]
  refine ⟨⟨?_,by omega⟩,by omega⟩
  simpa using hr.mapLe (induced_le G u v)
