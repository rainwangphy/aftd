import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.CutSymmetricBlocksMiddleJunctionNotRootMinimum
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoPos
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueRootedCount
import AFTD.Kb.Tcs.GraphGlueRightRootedCountAny
import AFTD.Kb.Tcs.GraphRootRehangConnectedSetDifference
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.GraphGlueRootedPairCount
import AFTD.Kb.Tcs.GraphGlueRightVertex
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwoRefl

/-!
# cut_terminal_port_decoration_strict_transport

Topic: graphs   Node: f551889343e4

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

A decoration at the larger rooted side of a symmetric block can be moved to the smaller rooted side, strictly decreasing the total count with fixed cut count. This includes arbitrary lengths of pendant bridge path.
-/

section
namespace CutPort1491
open CutFlower1491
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

end CutPort1491
end

section
namespace CutPort1491
open CutFlower1491
open CycleCut1491 CoreCut1491

theorem terminal_port_move {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (L : SimpleGraph A) (P : SimpleGraph B) (R : SimpleGraph C) (K : SimpleGraph D)
    (a : A) (u v : B) (b : C) (r : D) (ha : ∃x:A,x≠a) (hb : ∃x:C,x≠b) (hr : ∃x:D,x≠r)
    (hn : v≠u) (hL : L.Connected) (hP : P.Connected) (hR : R.Connected) (hK : K.Connected)
    (hsym : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hdom : connected_vertex_subset_count_through R b < connected_vertex_subset_count_through L a) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let G := graph_glue_at_root T R tv b
    let x := Sum.inl (Sum.inl a)
    let y := Sum.inl tv
    (graph_glue_at_root G K y r).Connected ∧
    cut_vertex_count (graph_glue_at_root G K y r)=cut_vertex_count (graph_glue_at_root G K x r) ∧
    connected_vertex_subset_count (graph_glue_at_root G K y r) < connected_vertex_subset_count (graph_glue_at_root G K x r) := by
  dsimp only
  let T := graph_glue_at_root L P a u
  let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
  let G := graph_glue_at_root T R tv b
  let X : ℤ := connected_vertex_subset_count_through L a
  let Y : ℤ := connected_vertex_subset_count_through R b
  let H : ℤ := connected_vertex_subset_count_through P u
  let p : ℤ := connected_vertex_subset_count_through_two P u v
  have hA : (connected_vertex_subset_count_through T (Sum.inl a):ℤ)=X*H := by
    dsimp only [T,X,H]
    exact_mod_cast graph_glue_rooted_count_product L P a u
  have hM : (connected_vertex_subset_count_through T tv:ℤ)=H+p*(X-1) := by
    have h := graph_glue_right_rooted_count_any L P a u v
    simpa only [T,tv,X,H,p,graph_glue_right_vertex,dif_neg hn,←hsym] using h
  have hAP : (connected_vertex_subset_count_through_two T (Sum.inl a) tv:ℤ)=X*p := by
    have h := graph_glue_rooted_pair_count L P a a u v hn
    rw [connected_vertex_subset_count_through_two_refl] at h
    dsimp only [T,tv,X,p]
    exact_mod_cast h
  have h0 : (connected_vertex_subset_count_through G (Sum.inl (Sum.inl a)):ℤ)=X*H+X*p*(Y-1) := by
    rw [graph_glue_rooted_count,hA,hAP]
  have h1 : (connected_vertex_subset_count_through G (Sum.inl tv):ℤ)=(H+p*(X-1))*Y := by
    rw [graph_glue_rooted_count_product,Nat.cast_mul,hM]
  have hdiff := mul_pos (show 0 < X-Y by dsimp [X,Y]; omega)
    (show 0 < H-p by dsimp [H,p]; have := pair_strict P u v hn.symm; omega)
  have hlt : connected_vertex_subset_count_through G (Sum.inl tv) < 
      connected_vertex_subset_count_through G (Sum.inl (Sum.inl a)) := by
    exact_mod_cast (show (connected_vertex_subset_count_through G (Sum.inl tv):ℤ) < 
      (connected_vertex_subset_count_through G (Sum.inl (Sum.inl a)):ℤ) by linarith only [h0,h1,hdiff])
  have hT := join_conn L P a u hL hP
  have hG := join_conn T R tv b hT hR
  have hxT := glue_new_cut L P a u ha ⟨v,hn⟩
  have hx := (left_cut T R tv (Sum.inl a) b (by simp [tv]) hR).2 hxT
  have hy := glue_new_cut T R tv b ⟨Sum.inl a,by simp [tv]⟩ hb
  exact rehang_cuts G K _ _ r hG hK hr hx hy hlt
end CutPort1491
end

theorem cut_terminal_port_decoration_strict_transport {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
    (L : SimpleGraph A) (P : SimpleGraph B) (R : SimpleGraph C) (K : SimpleGraph D)
    (a : A) (u v : B) (b : C) (r : D) (ha : ∃x:A,x≠a) (hb : ∃x:C,x≠b) (hr : ∃x:D,x≠r)
    (hn : v≠u) (hL : L.Connected) (hP : P.Connected) (hR : R.Connected) (hK : K.Connected)
    (hsym : connected_vertex_subset_count_through P u=connected_vertex_subset_count_through P v)
    (hdom : connected_vertex_subset_count_through R b < connected_vertex_subset_count_through L a) :
    let T := graph_glue_at_root L P a u
    let tv : A ⊕ {z : B // z≠u} := Sum.inr ⟨v,hn⟩
    let G := graph_glue_at_root T R tv b
    let x := Sum.inl (Sum.inl a)
    let y := Sum.inl tv
    (graph_glue_at_root G K y r).Connected ∧
    cut_vertex_count (graph_glue_at_root G K y r)=cut_vertex_count (graph_glue_at_root G K x r) ∧
    connected_vertex_subset_count (graph_glue_at_root G K y r) < connected_vertex_subset_count (graph_glue_at_root G K x r) := by exact CutPort1491.terminal_port_move L P R K a u v b r ha hb hr hn hL hP hR hK hsym hdom
