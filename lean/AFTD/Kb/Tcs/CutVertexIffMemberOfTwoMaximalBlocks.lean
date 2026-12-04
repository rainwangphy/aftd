import AFTD.Prelude
import AFTD.Kb.Tcs.CutMaximalBlockVertexIncidenceIsTree
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.F

/-!
# cut_vertex_iff_member_of_two_maximal_blocks

Topic: graphs   Node: c32fd1e68470

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

In a connected finite graph of order at least two a vertex is a cut vertex exactly when two distinct maximal nonseparable blocks contain it.
-/

section
namespace CutPeripheral1491
open CycleCut1491
variable {V : Type} [Fintype V] [DecidableEq V]
theorem first_neighbor {W : Type*} (G : SimpleGraph W) (h : G.Connected) (x y : W) (hn : x≠y) : ∃ z,G.Adj x z := by
  obtain ⟨p⟩ := h x y
  cases p with
  | nil => exact (hn rfl).elim
  | cons h _ => exact ⟨_,h⟩

theorem incidence_cut (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V) (u : V) :
    u∈cuts G ↔ ∃ B C : Block G, B≠C ∧ u∈B.val ∧ u∈C.val := by
  classical
  constructor
  · intro hcut
    obtain ⟨v,_,hv⟩ := (Finset.univ : Finset V).exists_mem_ne (by rw [Finset.card_univ]; omega) u
    obtain ⟨w,hw⟩ := first_neighbor G hg u v (Ne.symm hv)
    obtain ⟨B,hB,hu,_⟩ := edge_block G hw
    obtain ⟨f,hm,hf,hc,hx,hh⟩ := maximal_core_structure G hg B hB.1 hB.2
    obtain ⟨z,hz,hfz⟩ := (hh u hu).1 hcut
    let F := {y : V // f y=u}
    let a : F := ⟨u,hf u hu⟩
    let b : F := ⟨z,hfz⟩
    have hab : a≠b := fun h => hz (congrArg Subtype.val h).symm
    obtain ⟨y,hy⟩ := first_neighbor (G.induce {y | f y=u}) (hc u hu) a b hab
    have edge : G.Adj u y.val := hy
    have outside : y.val∉B := fun h => edge.ne (((hf _ h).symm.trans y.property).symm)
    obtain ⟨C,hC,huC,hyC⟩ := edge_block G edge
    refine ⟨⟨B,hB⟩,⟨C,hC⟩,?_,hu,huC⟩
    intro he; exact outside ((show C=B from (congrArg Subtype.val he).symm) ▸ hyC)
  · rintro ⟨B,C,hne,hu,hu'⟩
    obtain ⟨D,hD⟩ := extends_to_fibers G hg B.val B.property.1
    have he := B.property.2 _ hD D.block
    have huD : u∈D.core := he.symm ▸ hu
    obtain ⟨r,hr⟩ := other_block_label G B C hne D he
    obtain ⟨z,hz,hzu⟩ := C.val.exists_mem_ne C.property.1.1 u
    apply (fiber_cut_iff G hg D.core D.block D.root D.fixes D.cross u huD).2
    exact ⟨z,hzu,(hr z hz).trans ((hr u hu').symm.trans (D.fixes u huD))⟩
end CutPeripheral1491
end

theorem cut_vertex_iff_member_of_two_maximal_blocks {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hg : G.Connected) (hn : 2 ≤ Fintype.card V) (u : V) :
    u∈CycleCut1491.cuts G ↔ ∃ B C : CutPeripheral1491.Block G, B≠C ∧ u∈B.val ∧ u∈C.val := by exact CutPeripheral1491.incidence_cut G hg hn u
