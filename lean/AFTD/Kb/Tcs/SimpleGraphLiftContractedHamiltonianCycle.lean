import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphContractEdge
import AFTD.Kb.Tcs.SimpleGraphContractEdgeAdj
import AFTD.Kb.Tcs.SimpleGraphIsHamiltonianCycleEdgeSet
import AFTD.Kb.Tcs.SimpleGraphContractHamiltonianEdge
import AFTD.Kb.Tcs.Support

/-!
# simple_graph_lift_contracted_hamiltonian_cycle

Topic: graphs   Node: 45a3c2a25bd3

Provenance: helper lemma. Step in the proof of arXiv:2612.25268, Proposition 3 (PR-2927).

Let uv be an edge of a finite simple graph G of order at least four. If the contraction of v into u is Hamiltonian, G has either a Hamilton cycle using uv or a cycle of length one less than its order.
-/

namespace HamPreserve
open SimpleGraph Walk

lemma liftPath {V : Type*} {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    {a b : {w : V // w ≠ v}} (p : (simple_graph_contract_edge G u v).Walk a b)
    (hp : p.IsPath) (hc : (⟨u,huv⟩ : {w : V // w ≠ v}) ∉ p.support) :
    ∃ q : G.Walk a.val b.val, q.IsPath ∧ q.length = p.length ∧ u ∉ q.support ∧ v ∉ q.support := by
  let I := G.induce {w | w ≠ v}
  have no (z) (hz : z ∈ p.support) : z.val ≠ u := by
    intro e
    exact hc ((Subtype.ext e : z = ⟨u,huv⟩) ▸ hz)
  have sub : ∀ e ∈ p.edges, e ∈ I.edgeSet := by
    rintro ⟨x,y⟩ he
    have hh := (simple_graph_contract_edge_adj G u v x y).mp (p.edges_subset_edgeSet he)
    rcases hh.2 with h|h|h
    · exact h
    · exact (no x (p.fst_mem_support_of_mem_edges he) h.1).elim
    · exact (no y (p.snd_mem_support_of_mem_edges he) h.1).elim
  let j := (Embedding.induce {w | w ≠ v} (G:=G)).toHom
  let q := (p.transfer I sub).map j
  have inj : Function.Injective j := fun _ _ h => Subtype.ext h
  have len : q.length = p.length := by unfold q; rw [length_map,length_transfer]
  have avoid (x : V) (h : ∀ z ∈ p.support, j z ≠ x) : x ∉ q.support := by
    unfold q
    rw [Walk.support_map,support_transfer]
    intro hx
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp hx
    exact h z hz ez
  exact ⟨q,(hp.transfer sub).map inj,len,avoid u no,avoid v (fun z _ => z.property)⟩

lemma endpoints {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {u v a b : V} (huv : G.Adj u v) (hn : 4 ≤ Fintype.card V)
    (p : G.Walk a b) (hp : p.IsPath) (hl : p.length+3 = Fintype.card V)
    (hu : u ∉ p.support) (hv : v ∉ p.support)
    (ha : G.Adj u a ∨ G.Adj v a) (hb : G.Adj u b ∨ G.Adj v b) :
    (∃ S, simple_graph_is_hamiltonian_cycle_edge_set G S ∧ s(u,v) ∈ S) ∨
      ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ q.length = Fintype.card V - 1 := by
  have same (x : V) (hx : x ∉ p.support) (f : G.Adj x a) (g : G.Adj x b) :
      ∃ q : G.Walk x x, q.IsCycle ∧ q.length = Fintype.card V - 1 := by
    refine ⟨cons f (p.concat g.symm),?_⟩
    rw [isCycle_iff_isPath_tail_and_le_length,length_cons,length_concat]
    refine ⟨⟨?_,by omega⟩,by omega⟩
    simpa using (hp.concat hx (h:=g.symm))
  have diff (x y : V) (hx : x ∉ p.support) (hy : y ∉ p.support)
      (xy : G.Adj x y) (f : G.Adj x a) (g : G.Adj y b) :
      ∃ S, simple_graph_is_hamiltonian_cycle_edge_set G S ∧ s(y,x) ∈ S := by
    let q := cons xy.symm (cons f (p.concat g.symm))
    have hh : (cons f (p.concat g.symm)).IsPath := by
      apply (hp.concat hy g.symm).cons
      simp [support_concat,hx,xy.ne]
    refine ⟨q.edgeSet,⟨y,q,?_,rfl⟩,by simp [q]⟩
    unfold q
    rw [isHamiltonianCycle_iff_isCycle_and_length_eq,isCycle_iff_isPath_tail_and_le_length,
      length_cons,length_cons,length_concat]
    refine ⟨⟨?_,by omega⟩,by omega⟩
    simpa using hh
  rcases ha with fa|fa <;> rcases hb with fb|fb
  · exact Or.inr ⟨u,same u hu fa fb⟩
  · left
    rw [Sym2.eq_swap]
    exact diff u v hu hv huv fa fb
  · exact Or.inl (diff v u hv hu huv.symm fa fb)
  · exact Or.inr ⟨v,same v hv fa fb⟩

end HamPreserve

open HamPreserve SimpleGraph Walk

theorem simple_graph_lift_contracted_hamiltonian_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hn : 4 ≤ Fintype.card V) {u v : V} (huv : G.Adj u v)
    (hc : (simple_graph_contract_edge G u v).IsHamiltonian) :
    (∃ S, simple_graph_is_hamiltonian_cycle_edge_set G S ∧ s(u,v) ∈ S) ∨
      ∃ x, ∃ q : G.Walk x x, q.IsCycle ∧ q.length = Fintype.card V - 1 := by
  let c : {w : V // w ≠ v} := ⟨u,huv.ne⟩
  have card := cardDel v
  obtain ⟨_,r,hr⟩ := hc (by omega)
  have ht := hr.mem_support c
  have hh : (r.rotate c ht).IsHamiltonianCycle := by simpa
  obtain ⟨a,b,p,ha,hb,hp,hc',hl,_⟩ := splitCycle hh.isCycle
  rw [hh.length_eq] at hl
  have ends (x) (hx : (simple_graph_contract_edge G u v).Adj c x) :
      G.Adj u x.val ∨ G.Adj v x.val := by
    rcases (simple_graph_contract_edge_adj .. |>.mp hx).2 with h|h|h
    · exact Or.inl h
    · exact Or.inr h.2
    · exact (hx.ne (Subtype.ext h.1.symm)).elim
  obtain ⟨q,hq,he,hu,hv⟩ := liftPath huv.ne p hp hc'
  exact endpoints huv hn q hq (by omega) hu hv (ends a ha) (ends b hb.symm)
