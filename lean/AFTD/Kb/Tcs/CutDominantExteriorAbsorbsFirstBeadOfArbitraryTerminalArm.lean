import AFTD.Prelude
import AFTD.Kb.Tcs.GraphGlueCutVertexCountGeneral
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutAntipodalEndBeadAbsorptionArbitraryExterior
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.GraphGlueConnectedInducedCount
import AFTD.Kb.Tcs.BeadCountExpression
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.GlueVertexCardAddOne
import AFTD.Kb.Tcs.V

/-!
# cut_dominant_exterior_absorbs_first_bead_of_arbitrary_terminal_arm

Topic: graphs   Node: 31ea6a1bc963

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

For an arbitrary valid rooted exterior and a terminal arm with any finite sequence of antipodal blocks, absorb the first cycle into the terminal gadget and replace it by a bridge. If the exterior dominates the initial terminal-plus-bridges prefix, the replacement strictly lowers the count and preserves order, connectedness and cut count.
-/

section
namespace CutBranchBead1491
open CycleCut1491 CycleCut1491.Word

noncomputable abbrev attach (a : ℕ) (ha : 2 ≤ a) (w : List Block) (A : RootedGraph) : RootedGraph :=
  let T := w.foldl extend (first a ha)
  {V:=T.V ⊕ {z : A.V // z≠A.root},graph:=graph_glue_at_root T.graph A.graph T.root A.root,root:=Sum.inl T.root}

theorem count (a : ℕ) (ha : 2 ≤ a) (w : List Block) (A : RootedGraph) :
    (connected_vertex_subset_count (attach a ha w A).graph:ℤ)=join (w.foldl step (endpoint a)) (signature A) := by
  let T := w.foldl extend (first a ha)
  have hv := graph_glue_connected_induced_count T.graph A.graph T.root A.root
  have out : (connected_vertex_subset_count (attach a ha w A).graph:ℤ)=join (signature T) (signature A) := hv
  rw [out,show signature T=w.foldl step (endpoint a) by dsimp only [T]; rw [fold_sig,first_sig]]

theorem shape (a : ℕ) (ha : 2 ≤ a) (w : List Block) (A : RootedGraph) (hA : valid A) :
    (attach a ha w A).graph.Connected ∧
    Fintype.card (attach a ha w A).V + 1 = a+w.length+mass w+Fintype.card A.V ∧
    cut_vertex_count (attach a ha w A).graph = w.length+away A+1 := by
  let T := w.foldl extend (first a ha)
  have h := folds_valid (first a ha) (start_valid a ha).1 w
  have awayT : away T=w.length := by simpa [T,(start_valid a ha).2] using h.2
  have sizeT := fold_size (first a ha) w
  change Fintype.card T.V=Fintype.card (Fin a)+w.length+mass w at sizeT
  rw [Fintype.card_fin] at sizeT
  have hsize := glue_vertex_card_add_one (V:=T.V) A.root
  have hcut := CoreCut1491.glue_cut_formula T.graph A.graph T.root A.root h.1.1 hA.1 h.1.2 hA.2
  change cut_vertex_count (attach a ha w A).graph=away T+away A+1 at hcut
  exact ⟨join_conn T.graph A.graph T.root A.root h.1.1 hA.1,by rw [←sizeT]; exact hsize,awayT ▸ hcut⟩

theorem reduce (a l : ℕ) (ha : 2 ≤ a) (k : Block) (hk : 3 ≤ k.val) (rest : List Block) (A : RootedGraph)
    (hA : valid A) (hdom : 1+a.choose 2+l ≤ connected_vertex_subset_count_through A.graph A.root) :
    let G := attach a ha (List.replicate l bridge ++ k::rest) A
    let H := attach (a+k.val-2) (by omega) (List.replicate l bridge ++ bridge::rest) A
    G.graph.Connected ∧ H.graph.Connected ∧ Fintype.card H.V=Fintype.card G.V ∧
      cut_vertex_count H.graph=cut_vertex_count G.graph ∧
      connected_vertex_subset_count H.graph < connected_vertex_subset_count G.graph := by
  let b := a+k.val-2
  have hb : 2 ≤ b := by dsimp [b]; omega
  let r := List.replicate l bridge
  have old := shape a ha (r++k::rest) A hA
  have newG := shape b hb (r++bridge::rest) A hA
  have hnew := newG.2.1
  have hold := old.2.1
  simp only [r,List.length_append,List.length_replicate,List.length_cons,mass_append,mass_bridges,zero_add,mass_cons] at hnew hold
  have massB : bridge.val-2=0 := rfl
  have value : b=a+k.val-2 := rfl
  dsimp only
  refine ⟨old.1,newG.1,?_,?_,?_⟩
  · change Fintype.card (attach b hb (r++bridge::rest) A).V=Fintype.card (attach a ha (r++k::rest) A).V
    change Fintype.card (attach b hb (r++bridge::rest) A).V+1=_ at hnew
    change Fintype.card (attach a ha (r++k::rest) A).V+1=_ at hold
    omega
  · exact newG.2.2.trans ((by simp only [List.length_append,List.length_cons] : (r++bridge::rest).length+away A+1=(r++k::rest).length+away A+1).trans old.2.2.symm)
  · have pos : 0 ≤ (signature A).2 := by
      change 0 ≤ (connected_vertex_subset_count_through A.graph A.root:ℤ)-1
      omega
    have growth := fold_growth rest.reverse (signature A) pos
    have bound : x a+l ≤ (rest.reverse.foldl step (signature A)).2 := by
      rw [Nat.choose_two_right] at hdom
      change (connected_vertex_subset_count_through A.graph A.root:ℤ)-1+
        (rest.reverse.length:ℤ) ≤ _ at growth
      unfold x; omega
    have numeric : join ((r++bridge::rest).foldl step (endpoint b)) (signature A) < 
        join ((r++k::rest).foldl step (endpoint a)) (signature A) := by
      simp only [List.foldl_append,List.foldl_cons,r]
      rw [turn _ _ rest,turn _ _ rest,one_term,one_term]
      exact absorb_relaxed a k l ha hk _ _ bound
    rw [←count b hb,←count a ha] at numeric
    exact_mod_cast numeric
end CutBranchBead1491
end

theorem cut_dominant_exterior_absorbs_first_bead_of_arbitrary_terminal_arm (a l : ℕ) (ha : 2 ≤ a) (k : CycleCut1491.Word.Block) (hk : 3 ≤ k.val) (rest : List CycleCut1491.Word.Block) (A : CycleCut1491.Word.RootedGraph)
    (hA : CycleCut1491.Word.valid A) (hdom : 1+a.choose 2+l ≤ connected_vertex_subset_count_through A.graph A.root) :
    let G := CutBranchBead1491.attach a ha (List.replicate l CycleCut1491.Word.bridge ++ k::rest) A
    let H := CutBranchBead1491.attach (a+k.val-2) (by omega) (List.replicate l CycleCut1491.Word.bridge ++ CycleCut1491.Word.bridge::rest) A
    G.graph.Connected ∧ H.graph.Connected ∧ Fintype.card H.V=Fintype.card G.V ∧
      cut_vertex_count H.graph=cut_vertex_count G.graph ∧
      connected_vertex_subset_count H.graph < connected_vertex_subset_count G.graph := by exact CutBranchBead1491.reduce a l ha k hk rest A hA hdom
