import AFTD.Prelude
import AFTD.Kb.Tcs.CutBranchingBlockHasSimpleOuterBranchesForAnyAnchor
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# cut_maximal_block_vertex_incidence_is_tree

Topic: graphs   Node: 247f498f4384

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

The bipartite incidence graph of all vertices and maximal nonseparable blocks of a connected finite graph is a tree. Its non-cut vertices are retained as pendant vertices when the graph has at least two vertices.
-/

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]

theorem edge_block (G : SimpleGraph V) {u v : V} (h : G.Adj u v) :
    ∃ B : Finset V, MaxBlock G B ∧ u∈B ∧ v∈B := by
  classical
  let S : Finset V := {u,v}
  have single (t : V) : (G.induce (↑({t}:Finset V):Set V)).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨⟨t,Finset.mem_singleton_self _⟩,fun w => ?_⟩
    have eq : w=⟨t,Finset.mem_singleton_self _⟩ := Subtype.ext (Finset.mem_singleton.mp w.property)
    rw [eq]
  have pair : (S:Set V)=({u,v}:Set V) := by ext z; simp [S]
  have hS : Nonseparable G S := by
    refine ⟨by simp [S,h.ne],by rw [pair]; exact SimpleGraph.induce_pair_connected_of_adj h,?_⟩
    intro x hx
    rcases (show x=u ∨ x=v by simpa [S] using hx) with he|he
    · rw [he,show S.erase u={v} by ext z; simp [S]; grind [h.ne]]
      exact single v
    · rw [he,show S.erase v={u} by ext z; simp [S]; grind [h.ne]]
      exact single u
  obtain ⟨B,hb,hmax⟩ := extend_maximal G S hS
  exact ⟨B,hmax,hb (by simp [S]),hb (by simp [S])⟩

abbrev Block (G : SimpleGraph V) := { B : Finset V // MaxBlock G B }
abbrev Node (G : SimpleGraph V) := V ⊕ Block G
def incidence (G : SimpleGraph V) : SimpleGraph (Node G) where
  Adj a b := match a,b with
    | .inl v, .inr B | .inr B,.inl v => v∈B.val
    | _,_ => False
  symm := ⟨fun a b => by cases a <;> cases b <;> exact id⟩
  loopless := ⟨by rintro (v|B) <;> exact id⟩

theorem incidence_conn (G : SimpleGraph V) (hg : G.Connected) : (incidence G).Connected := by
  let I := incidence G
  have link {u v : V} (h : G.Adj u v) : I.Reachable (.inl u) (.inl v) := by
    obtain ⟨B,hb,hu,hv⟩ := edge_block G h
    let b : Block G := ⟨B,hb⟩
    exact (SimpleGraph.Adj.reachable (show I.Adj (.inl u) (.inr b) from hu)).trans
      (SimpleGraph.Adj.reachable (show I.Adj (.inr b) (.inl v) from hv))
  have path {u v : V} (p : G.Walk u v) : I.Reachable (.inl u) (.inl v) := by
    induction p with
    | nil => exact .refl _
    | cons h _ ih => exact (link h).trans ih
  obtain ⟨s⟩ := hg.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨.inl s,?_⟩
  rintro (v|B)
  · obtain ⟨p⟩ := hg s v; exact path p
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < B.val.card by have := B.property.1.1; omega)
    obtain ⟨p⟩ := hg s v
    exact (path p).trans (SimpleGraph.Adj.reachable (show I.Adj (.inl v) (.inr B) from hv))

theorem other_block_label (G : SimpleGraph V) (B C : Block G) (h : B≠C) (D : Fibers G) (he : D.core=B.val) :
    ∃ r : V, ∀ x∈C.val,D.root x=r := by
  obtain ⟨x,hx,hout⟩ : ∃x∈C.val,x∉D.core := by
    by_contra! hs
    have hb : C.val⊆B.val := he ▸ hs
    exact h (Subtype.ext (C.property.2 _ hb B.property.1))
  exact ⟨D.root x,monochrome G D.core C.val C.property.1 D.root D.root_mem D.fixes D.cross x hx hout⟩
end CutPeripheral1491
end

section
namespace CutPeripheral1491
open CycleCut1491
open scoped Sym2
variable {V : Type} [Fintype V] [DecidableEq V]

theorem incidence_bridge (G : SimpleGraph V) (hg : G.Connected) (u : V) (B : Block G) (hu : u∈B.val) :
    (incidence G).IsBridge s(Sum.inl u,Sum.inr B) := by
  classical
  obtain ⟨D,hD⟩ := extends_to_fibers G hg B.val B.property.1
  have he := B.property.2 _ hD D.block
  let I := incidence G
  let N := I.deleteEdges {s(Sum.inl u,Sum.inr B)}
  let side : Node G → Prop
    | .inl v => D.root v=u
    | .inr C => C≠B ∧ ∀ x∈C.val,D.root x=u
  have lim (x : V) (C : Block G) (adj : N.Adj (.inl x) (.inr C)) : side (.inl x) ↔ side (.inr C) := by
    obtain ⟨hx,hn⟩ := SimpleGraph.deleteEdges_adj.mp adj
    change x∈C.val at hx
    constructor
    · intro hxu
      change D.root x=u at hxu
      have cn : C≠B := by
        rintro rfl
        have hxc : x∈D.core := he.symm ▸ hx
        have eq : x=u := (D.fixes x hxc).symm.trans hxu
        exact hn (by rw [eq]; simp)
      obtain ⟨r,hr⟩ := other_block_label G B C (Ne.symm cn) D he
      exact ⟨cn,fun y hy => (hr y hy).trans ((hr x hx).symm.trans hxu)⟩
    · intro hh; exact hh.2 x hx
  have step (a b : Node G) (h : N.Adj a b) : side a ↔ side b := by
    cases a with
    | inl x =>
      cases b with
      | inl y => exact (SimpleGraph.deleteEdges_adj.mp h).1.elim
      | inr C => exact lim x C h
    | inr C =>
      cases b with
      | inl y => exact (lim y C h.symm).symm
      | inr E => exact (SimpleGraph.deleteEdges_adj.mp h).1.elim
  have walk {a b : Node G} (p : N.Walk a b) : side a ↔ side b := by
    induction p with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (step _ _ h).trans ih
  apply SimpleGraph.isBridge_iff.mpr
  rintro ⟨p⟩
  have bad := (walk p).mp (show side (.inl u) from D.fixes u (he.symm ▸ hu))
  exact bad.1 rfl

theorem incidence_tree (G : SimpleGraph V) (hg : G.Connected) : (incidence G).IsTree := by
  refine ⟨incidence_conn G hg,SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr ?_⟩
  rintro (u|B) (v|C) h
  · exact h.elim
  · exact incidence_bridge G hg u C h
  · rw [Sym2.eq_swap]; exact incidence_bridge G hg v B h
  · exact h.elim
end CutPeripheral1491
end

theorem cut_maximal_block_vertex_incidence_is_tree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) : (CutPeripheral1491.incidence G).IsTree := by exact CutPeripheral1491.incidence_tree G hg
