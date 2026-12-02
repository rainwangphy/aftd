import AFTD.Prelude
import AFTD.Kb.Tcs.MstWeight

/-!
# mst_weight_relabel_equiv

Topic: algorithms   Node: 35e231bdd4e1

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

Relabelling the vertices of a finite simple graph by an equivalence preserves its minimum spanning tree weight when the edge weights are transported accordingly.
-/

open scoped Classical
open Finset

private noncomputable def relabel_edge_weight_sum_1390 {Z : Type*} [Fintype Z] (H : SimpleGraph Z)
    (w : Sym2 Z → ℝ) : ℝ := ∑ e ∈ H.edgeSet.toFinite.toFinset, w e

private lemma relabel_edge_weight_sum_eq_1390 {Z : Type*} [Fintype Z] (H : SimpleGraph Z)
    [Fintype H.edgeSet] (w : Sym2 Z → ℝ) :
    (∑ e ∈ H.edgeFinset, w e) = relabel_edge_weight_sum_1390 H w := by
  unfold relabel_edge_weight_sum_1390
  apply Finset.sum_congr
  · ext e
    simp only [SimpleGraph.mem_edgeFinset, Set.Finite.mem_toFinset]
  · intro e he; rfl

private lemma map_comap_equiv_1390 {V W : Type*} (e : V ≃ W) (H : SimpleGraph W) :
    (H.comap e).map e.toEmbedding = H := by
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩
    exact h
  · intro h
    refine ⟨e.symm u,e.symm v,?_,e.apply_symm_apply u,e.apply_symm_apply v⟩
    simpa using h

private lemma weight_map_equiv_1390 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (H : SimpleGraph V) (w : Sym2 W → ℝ) :
    (∑ z ∈ (H.map e.toEmbedding).edgeFinset, w z) =
      ∑ z ∈ H.edgeFinset, w (z.map e) := by
  classical
  rw [SimpleGraph.edgeFinset_map, Finset.sum_map]
  rfl

theorem mst_weight_relabel_equiv {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (G : SimpleGraph V) (w : Sym2 W → ℝ) :
    mst_weight (G.map e.toEmbedding) w = mst_weight G (fun z => w (z.map e)) := by
  classical
  let S : Set ℝ := {x | ∃ H : SimpleGraph W, ∃ _ : H ≤ G.map e.toEmbedding, ∃ _ : H.IsTree,
    (∑ z ∈ H.edgeFinset, w z) = x}
  let R : Set ℝ := {x | ∃ T : SimpleGraph V, ∃ _ : T ≤ G, ∃ _ : T.IsTree,
    (∑ z ∈ T.edgeFinset, w (z.map e)) = x}
  have eq : S = R := by
    ext z
    constructor
    · rintro ⟨H,hHG,hH,hweight⟩
      let T := H.comap e
      have hle : T ≤ G := by
        change H.comap e.toEmbedding ≤ G
        rw [← SimpleGraph.comap_map_eq e.toEmbedding G]
        exact SimpleGraph.comap_monotone e.toEmbedding hHG
      have ht : T.IsTree := (SimpleGraph.Iso.comap e H).isTree_iff.mpr hH
      have me : T.map e.toEmbedding = H := map_comap_equiv_1390 e H
      refine ⟨T,hle,ht,?_⟩
      have hc := weight_map_equiv_1390 e T w
      simp only [relabel_edge_weight_sum_eq_1390] at hc hweight ⊢
      rw [me] at hc
      exact hc.symm.trans hweight
    · rintro ⟨T,hTG,hT,hweight⟩
      let H := T.map e.toEmbedding
      have hle : H ≤ G.map e.toEmbedding := SimpleGraph.map_monotone e hTG
      have ht : H.IsTree := (SimpleGraph.Iso.map e T).isTree_iff.mp hT
      refine ⟨H,hle,ht,?_⟩
      have hc := weight_map_equiv_1390 e T w
      simp only [relabel_edge_weight_sum_eq_1390] at hc hweight ⊢
      exact hc.trans hweight
  change sInf S = sInf R
  rw [eq]
