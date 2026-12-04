import AFTD.Prelude
import AFTD.Kb.Tcs.CutSymmetricBlocksMiddleJunctionNotRootMinimum
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphRootRehangConnectedSetDifference

/-!
# cut_two_symmetric_blocks_admit_strict_middle_decoration_rehang

Topic: graphs   Node: 6994d27db0a8

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Any nontrivial connected decoration attached at the junction between two symmetric two-root blocks can be relocated to one adjacent junction while preserving connectedness and the cut count and strictly decreasing the number of connected induced sets.
-/

section
namespace CutFlower1491
open CycleCut1491 CoreCut1491
theorem rehang_cuts {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (K : SimpleGraph W) (x y : V) (r : W)
    (hH : H.Connected) (hK : K.Connected) (hw : ∃w:W,w≠r)
    (hx : x∈cuts H) (hy : y∈cuts H)
    (hlt : connected_vertex_subset_count_through H y < connected_vertex_subset_count_through H x) :
    (graph_glue_at_root H K y r).Connected ∧
    cut_vertex_count (graph_glue_at_root H K y r) = cut_vertex_count (graph_glue_at_root H K x r) ∧
    connected_vertex_subset_count (graph_glue_at_root H K y r) < connected_vertex_subset_count (graph_glue_at_root H K x r) := by
  have hxy : x≠y := fun e => (e ▸ hlt).false
  have hx' := glue_cut_formula H K x r hH hK ⟨y,hxy.symm⟩ hw
  have hy' := glue_cut_formula H K y r hH hK ⟨x,hxy⟩ hw
  rw [Finset.card_erase_of_mem hx] at hx'
  rw [Finset.card_erase_of_mem hy] at hy'
  obtain ⟨w,hw⟩ := hw
  have hs := pair_strict K r w hw.symm
  have hp := connected_vertex_subset_count_through_two_pos K r w hK
  have hwgt : 0 < (connected_vertex_subset_count_through K r : ℤ)-1 := by omega
  have hd : 0 < (connected_vertex_subset_count_through H x:ℤ) - (connected_vertex_subset_count_through H y:ℤ) := by omega
  have hm := mul_pos hwgt hd
  have he := graph_root_rehang_connected_set_difference H K x y r
  exact ⟨join_conn _ _ _ _ hH hK,hy'.trans hx'.symm,by omega⟩

theorem middle_move {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (L : SimpleGraph A) (P : SimpleGraph B) (Q : SimpleGraph C) (R : SimpleGraph D) (K : SimpleGraph E)
    (a : A) (u v : B) (s t : C) (b : D) (r : E)
    (ha : ∃z:A,z≠a) (hb : ∃z:D,z≠b) (hr : ∃z:E,z≠r)
    (hn : v≠u) (hm : t≠s) (hL : L.Connected) (hP : P.Connected) (hQ : Q.Connected)
    (hR : R.Connected) (hK : K.Connected)
    (hpre : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hsuf : connected_vertex_subset_count_through Q s=connected_vertex_subset_count_through Q t) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let U := graph_glue_at_root T Q tv s
    let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
    let G := graph_glue_at_root U R ut b
    let x := Sum.inl (Sum.inl (Sum.inl a))
    let y := Sum.inl (Sum.inl tv)
    let z := Sum.inl ut
    ∃ w, (w=x ∨ w=z) ∧ (graph_glue_at_root G K w r).Connected ∧
      cut_vertex_count (graph_glue_at_root G K w r)=cut_vertex_count (graph_glue_at_root G K y r) ∧
      connected_vertex_subset_count (graph_glue_at_root G K w r) < connected_vertex_subset_count (graph_glue_at_root G K y r) := by
  let T := graph_glue_at_root L P a u
  let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
  let U := graph_glue_at_root T Q tv s
  let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
  let G := graph_glue_at_root U R ut b
  have hT := join_conn L P a u hL hP
  have hU := join_conn T Q tv s hT hQ
  have hG := join_conn U R ut b hU hR
  have hxT := glue_new_cut L P a u ha ⟨v,hn⟩
  have hxU := (left_cut T Q tv (Sum.inl a) s (by simp [tv]) hQ).2 hxT
  have hyU := glue_new_cut T Q tv s ⟨Sum.inl a,by simp [tv]⟩ ⟨t,hm⟩
  have hx := (left_cut U R ut (Sum.inl (Sum.inl a)) b (by simp [ut]) hR).2 hxU
  have hy := (left_cut U R ut (Sum.inl tv) b (by simp [ut]) hR).2 hyU
  have hz := glue_new_cut U R ut b ⟨Sum.inl tv,by simp [ut]⟩ hb
  have h := middle_graph L P Q R a u v s t b hn hm hP hQ hpre hsuf
  rcases h with h | h
  · exact ⟨_,Or.inl rfl,rehang_cuts G K _ _ r hG hK hr hy hx h⟩
  · exact ⟨_,Or.inr rfl,rehang_cuts G K _ _ r hG hK hr hy hz h⟩
end CutFlower1491
end

theorem cut_two_symmetric_blocks_admit_strict_middle_decoration_rehang {A B C D E : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]
    (L : SimpleGraph A) (P : SimpleGraph B) (Q : SimpleGraph C) (R : SimpleGraph D) (K : SimpleGraph E)
    (a : A) (u v : B) (s t : C) (b : D) (r : E)
    (ha : ∃z:A,z≠a) (hb : ∃z:D,z≠b) (hr : ∃z:E,z≠r)
    (hn : v≠u) (hm : t≠s) (hL : L.Connected) (hP : P.Connected) (hQ : Q.Connected)
    (hR : R.Connected) (hK : K.Connected)
    (hpre : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hsuf : connected_vertex_subset_count_through Q s=connected_vertex_subset_count_through Q t) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let U := graph_glue_at_root T Q tv s
    let ut : (A ⊕ {z : B // z≠u}) ⊕ {z : C // z≠s} := Sum.inr ⟨t,hm⟩
    let G := graph_glue_at_root U R ut b
    let x := Sum.inl (Sum.inl (Sum.inl a))
    let y := Sum.inl (Sum.inl tv)
    let z := Sum.inl ut
    ∃ w, (w=x ∨ w=z) ∧ (graph_glue_at_root G K w r).Connected ∧
      cut_vertex_count (graph_glue_at_root G K w r)=cut_vertex_count (graph_glue_at_root G K y r) ∧
      connected_vertex_subset_count (graph_glue_at_root G K w r) < connected_vertex_subset_count (graph_glue_at_root G K y r) := by exact CutFlower1491.middle_move L P Q R K a u v s t b r ha hb hr hn hm hL hP hQ hR hK hpre hsuf
