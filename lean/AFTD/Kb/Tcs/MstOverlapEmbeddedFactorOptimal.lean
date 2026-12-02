import AFTD.Prelude
import AFTD.Kb.Tcs.MstSingleVertexOverlapFactorOptimal
import AFTD.Kb.Tcs.MstWeightRelabelEquiv
import AFTD.Kb.Tcs.MstWeight

/-!
# mst_overlap_embedded_factor_optimal

Topic: algorithms   Node: 5b478761aa77

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

For a minimum spanning tree on a finite graph split at one vertex, pulling back the tree along an embedding whose image is one whole factor yields a minimum spanning tree of the pulled-back factor, with transported edge weights.
-/

open scoped Classical
open Finset

private lemma map_comap_equiv_local_1390 {V W : Type*} (e : V ≃ W) (H : SimpleGraph W) :
    (H.comap e).map e.toEmbedding = H := by
  ext u v
  rw [SimpleGraph.map_adj]
  constructor
  · rintro ⟨x,y,h,rfl,rfl⟩; exact h
  · intro h
    refine ⟨e.symm u,e.symm v,?_,e.apply_symm_apply u,e.apply_symm_apply v⟩
    simpa using h

private noncomputable def comap_edge_weight_1390 {Z : Type*} [Fintype Z] (H : SimpleGraph Z)
    (w : Sym2 Z → ℝ) : ℝ := ∑ e ∈ H.edgeSet.toFinite.toFinset, w e

private lemma comap_edge_weight_eq_1390 {Z : Type*} [Fintype Z] (H : SimpleGraph Z)
    [Fintype H.edgeSet] (w : Sym2 Z → ℝ) :
    (∑ e ∈ H.edgeFinset, w e) = comap_edge_weight_1390 H w := by
  unfold comap_edge_weight_1390
  apply Finset.sum_congr
  · ext e
    simp only [SimpleGraph.mem_edgeFinset, Set.Finite.mem_toFinset]
  · intro e he; rfl

private lemma mst_comap_equiv_optimal_1390 {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (G T : SimpleGraph W) (w : Sym2 W → ℝ)
    (hopt : (∑ z ∈ T.edgeFinset, w z) = mst_weight G w) :
    (∑ z ∈ (T.comap e).edgeFinset, w (z.map e)) =
      mst_weight (G.comap e) (fun z => w (z.map e)) := by
  classical
  have hweight := mst_weight_relabel_equiv e (G.comap e) w
  rw [map_comap_equiv_local_1390] at hweight
  have hsum : (∑ z ∈ ((T.comap e).map e.toEmbedding).edgeFinset, w z) =
      ∑ z ∈ (T.comap e).edgeFinset, w (z.map e) := by
    rw [SimpleGraph.edgeFinset_map, Finset.sum_map]
    rfl
  simp only [comap_edge_weight_eq_1390] at hsum hopt ⊢
  rw [map_comap_equiv_local_1390] at hsum
  rw [← hsum, ← hweight]
  exact hopt

theorem mst_overlap_embedded_factor_optimal {X Z : Type*}
    [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (G T : SimpleGraph Z) (w : Sym2 Z → ℝ) (hle : T ≤ G) (ht : T.IsTree)
    (hopt : (∑ e ∈ T.edgeFinset, w e) = mst_weight G w)
    (A B : Finset Z) (r : Z) (hu : A ∪ B = Finset.univ) (hi : A ∩ B = {r})
    (cover : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (f : X ↪ Z) (image : Set.range f = (↑A : Set Z)) :
    (∑ e ∈ (T.comap f).edgeFinset, w (e.map f)) =
      mst_weight (G.comap f) (fun e => w (e.map f)) := by
  classical
  have member (x : X) : f x ∈ A := by
    have h : f x ∈ Set.range f := ⟨x,rfl⟩
    rw [image] at h
    exact h
  let p : X → (↑A : Set Z) := fun x => ⟨f x,member x⟩
  have bij : Function.Bijective p := by
    constructor
    · intro x y h
      exact f.injective (congrArg Subtype.val h)
    · intro y
      have hy : y.val ∈ Set.range f := by rw [image]; exact y.property
      obtain ⟨x,hx⟩ := hy
      exact ⟨x,Subtype.ext hx⟩
  let e : X ≃ (↑A : Set Z) := Equiv.ofBijective p bij
  have he (x : X) : (e x).val = f x := rfl
  let wa : Sym2 (↑A : Set Z) → ℝ := fun z => w (z.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))))
  have part := (mst_single_vertex_overlap_factor_optimal G T w hle ht hopt A B r hu hi cover).1
  have h := mst_comap_equiv_optimal_1390 e (G.induce (↑A : Set Z)) (T.induce (↑A : Set Z)) wa part
  have hT : (T.induce (↑A : Set Z)).comap e = T.comap f := by
    ext x y
    change T.Adj (e x).val (e y).val ↔ T.Adj (f x) (f y)
    simp only [he]
  have hG : (G.induce (↑A : Set Z)).comap e = G.comap f := by
    ext x y
    change G.Adj (e x).val (e y).val ↔ G.Adj (f x) (f y)
    simp only [he]
  have hw : (fun z : Sym2 X => wa (z.map e)) = (fun z => w (z.map f)) := by
    funext z
    simp only [wa, Sym2.map_map]
    congr 1
  simp only [comap_edge_weight_eq_1390] at h ⊢
  rw [hT,hG,hw] at h
  exact h
