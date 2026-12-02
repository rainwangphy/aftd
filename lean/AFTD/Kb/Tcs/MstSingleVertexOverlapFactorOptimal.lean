import AFTD.Prelude
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.TreeSingleVertexOverlapInducedTrees
import AFTD.Kb.Tcs.TreesSingleVertexGluing
import AFTD.Kb.Tcs.V

/-!
# mst_single_vertex_overlap_factor_optimal

Topic: algorithms   Node: 7446ed943b9a

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; formalization of the one-point-sum comparison adversary.

If a finite graph splits into two edge-contained vertex sets meeting at one vertex, then any minimum spanning tree restricts to a minimum spanning tree of each induced factor, with the weights pulled back from the original graph.
-/

open scoped Classical
open Finset

private noncomputable def edge_weight_sum_1390 {Z : Type*} [Fintype Z] (H : SimpleGraph Z)
    (w : Sym2 Z → ℝ) : ℝ := ∑ e ∈ H.edgeSet.toFinite.toFinset, w e

private lemma edge_weight_sum_eq_1390 {Z : Type*} [Fintype Z] (H : SimpleGraph Z)
    [Fintype H.edgeSet] (w : Sym2 Z → ℝ) :
    (∑ e ∈ H.edgeFinset, w e) = edge_weight_sum_1390 H w := by
  unfold edge_weight_sum_1390
  apply Finset.sum_congr
  · ext e
    simp only [SimpleGraph.mem_edgeFinset, Set.Finite.mem_toFinset]
  · intro e he; rfl

private lemma graph_weight_single_overlap_split_1390 {Z : Type*} [Fintype Z] [DecidableEq Z]
    (T : SimpleGraph Z) (A B : Finset Z) (r : Z) (hab : A ∩ B = {r})
    (cover : ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (w : Sym2 Z → ℝ) :
    (∑ e ∈ T.edgeFinset, w e) =
      (∑ e ∈ (T.induce (↑A : Set Z)).edgeFinset,
        w (e.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))))) +
      (∑ e ∈ (T.induce (↑B : Set Z)).edgeFinset,
        w (e.map (Function.Embedding.subtype (· ∈ (↑B : Set Z))))) := by
  let EA := T.edgeFinset ∩ A.sym2
  let EB := T.edgeFinset ∩ B.sym2
  have hd : Disjoint EA EB := by
    apply Finset.disjoint_left.mpr
    intro e hA hB
    have he : e ∈ T.edgeFinset := (Finset.mem_inter.mp hA).1
    have hAs := (Finset.mem_inter.mp hA).2
    have hBs := (Finset.mem_inter.mp hB).2
    induction e using Sym2.inductionOn with
    | hf x y =>
      have a := Finset.mk_mem_sym2_iff.mp hAs
      have b := Finset.mk_mem_sym2_iff.mp hBs
      have ex : x = r := by
        have hx : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨a.1,b.1⟩
        simpa [hab] using hx
      have ey : y = r := by
        have hy : y ∈ A ∩ B := Finset.mem_inter.mpr ⟨a.2,b.2⟩
        simpa [hab] using hy
      have adj := (T.mem_edgeFinset).mp he
      subst x
      subst y
      exact adj.ne rfl
  have hunion : EA ∪ EB = T.edgeFinset := by
    ext e
    constructor
    · intro h
      rcases Finset.mem_union.mp h with h | h <;> exact (Finset.mem_inter.mp h).1
    · intro he
      induction e using Sym2.inductionOn with
      | hf x y =>
        have adj := (T.mem_edgeFinset).mp he
        rcases cover x y adj with a | b
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨he, Finset.mk_mem_sym2_iff.mpr a⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, Finset.mk_mem_sym2_iff.mpr b⟩)
  have hA := SimpleGraph.map_edgeFinset_induce (G := T) (s := (↑A : Set Z))
  have hB := SimpleGraph.map_edgeFinset_induce (G := T) (s := (↑B : Set Z))
  simp only [Finset.toFinset_coe] at hA hB
  have hA' : (T.induce (↑A : Set Z)).edgeFinset.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))).sym2Map = EA := by
    ext e
    have he := congrArg (fun S : Finset (Sym2 Z) => e ∈ S) hA
    simpa only [EA,Finset.mem_map,SimpleGraph.mem_edgeFinset] using (iff_of_eq he)
  have hB' : (T.induce (↑B : Set Z)).edgeFinset.map (Function.Embedding.subtype (· ∈ (↑B : Set Z))).sym2Map = EB := by
    ext e
    have he := congrArg (fun S : Finset (Sym2 Z) => e ∈ S) hB
    simpa only [EB,Finset.mem_map,SimpleGraph.mem_edgeFinset] using (iff_of_eq he)
  calc
    _ = ∑ e ∈ EA ∪ EB, w e := by rw [hunion]
    _ = (∑ e ∈ EA, w e) + ∑ e ∈ EB, w e := Finset.sum_union hd
    _ = _ := by
      rw [← hA', ← hB', Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.sym2Map_apply]

private lemma glued_restrictions_first_1390 {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A B : Finset Z) (r : Z) (hi : A ∩ B = {r})
    (TA : SimpleGraph (↑A : Set Z)) (TB : SimpleGraph (↑B : Set Z)) :
    (TA.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))) ⊔
      TB.map (Function.Embedding.subtype (· ∈ (↑B : Set Z)))).induce (↑A : Set Z) = TA := by
  let fa := Function.Embedding.subtype (· ∈ (↑A : Set Z))
  let fb := Function.Embedding.subtype (· ∈ (↑B : Set Z))
  let GA : SimpleGraph Z := TA.map fa
  let GB : SimpleGraph Z := TB.map fb
  have noB (x y : ↑(↑A : Set Z)) : ¬GB.Adj (fa x) (fa y) := by
    intro adj
    obtain ⟨u,v,edge,eu,ev⟩ := (SimpleGraph.map_adj fb TB (fa x) (fa y)).mp adj
    change (u : Z) = (x : Z) at eu
    change (v : Z) = (y : Z) at ev
    have xb : (x : Z) ∈ B := eu ▸ u.2
    have yb : (y : Z) ∈ B := ev ▸ v.2
    have ex : (x : Z) = r := by
      have h : (x : Z) ∈ A ∩ B := Finset.mem_inter.mpr ⟨x.2,xb⟩
      simpa [hi] using h
    have ey : (y : Z) = r := by
      have h : (y : Z) ∈ A ∩ B := Finset.mem_inter.mpr ⟨y.2,yb⟩
      simpa [hi] using h
    have eq : (x : Z) = y := ex.trans ey.symm
    exact adj.ne eq
  ext x y
  change (GA.Adj (fa x) (fa y) ∨ GB.Adj (fa x) (fa y)) ↔ TA.Adj x y
  have hinj : GA.Adj (fa x) (fa y) ↔ TA.Adj x y := by
    change (TA.map fa).Adj (fa x) (fa y) ↔ TA.Adj x y
    simpa using (SimpleGraph.Embedding.map fa TA).map_adj_iff (v := x) (w := y)
  rw [hinj]
  exact or_iff_left (noB x y)

private lemma glued_restrictions_second_1390 {Z : Type*} [Fintype Z] [DecidableEq Z]
    (A B : Finset Z) (r : Z) (hi : A ∩ B = {r})
    (TA : SimpleGraph (↑A : Set Z)) (TB : SimpleGraph (↑B : Set Z)) :
    (TA.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))) ⊔
      TB.map (Function.Embedding.subtype (· ∈ (↑B : Set Z)))).induce (↑B : Set Z) = TB := by
  have hi' : B ∩ A = {r} := by simpa [Finset.inter_comm] using hi
  simpa [sup_comm] using glued_restrictions_first_1390 B A r hi' TB TA

private lemma mst_overlap_first_factor_optimal_1390 {Z : Type*} [Fintype Z] [DecidableEq Z]
    (G T : SimpleGraph Z) (w : Sym2 Z → ℝ) (hle : T ≤ G) (ht : T.IsTree)
    (hopt : (∑ e ∈ T.edgeFinset, w e) = mst_weight G w)
    (A B : Finset Z) (r : Z) (hu : A ∪ B = Finset.univ) (hi : A ∩ B = {r})
    (cover : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    (∑ e ∈ (T.induce (↑A : Set Z)).edgeFinset,
      w (e.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))))) =
    mst_weight (G.induce (↑A : Set Z))
      (fun e => w (e.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))))) := by
  classical
  letI : Fintype (↑A : Set Z) := FinsetCoe.fintype A
  letI : Fintype (↑B : Set Z) := FinsetCoe.fintype B
  let fa := Function.Embedding.subtype (· ∈ (↑A : Set Z))
  let fb := Function.Embedding.subtype (· ∈ (↑B : Set Z))
  let TA := T.induce (↑A : Set Z)
  let TB := T.induce (↑B : Set Z)
  let GA := G.induce (↑A : Set Z)
  let wA : Sym2 (↑A : Set Z) → ℝ := fun e => w (e.map fa)
  let wB : Sym2 (↑B : Set Z) → ℝ := fun e => w (e.map fb)
  have ct : ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) :=
    fun u v h => cover u v (hle h)
  have hparts := tree_single_vertex_overlap_induced_trees T ht A B r hu hi ct
  have hTA : TA.IsTree := hparts.1
  have hTB : TB.IsTree := hparts.2
  have hTAle : TA ≤ GA := fun u v h => hle h
  have hTBle : TB ≤ G.induce (↑B : Set Z) := fun u v h => hle h
  let S : Set ℝ := {x | ∃ Q : SimpleGraph (↑A : Set Z), ∃ _ : Q ≤ GA, ∃ _ : Q.IsTree,
    (∑ e ∈ Q.edgeFinset, wA e) = x}
  let U : Set ℝ := {x | ∃ Q : SimpleGraph Z, ∃ _ : Q ≤ G, ∃ _ : Q.IsTree,
    (∑ e ∈ Q.edgeFinset, w e) = x}
  have hSfin : S.Finite := by
    apply (Set.finite_range (fun Q : SimpleGraph (↑A : Set Z) => ∑ e ∈ Q.edgeFinset, wA e)).subset
    rintro x ⟨Q,_,_,rfl⟩; exact ⟨Q,rfl⟩
  have hUfin : U.Finite := by
    apply (Set.finite_range (fun Q : SimpleGraph Z => ∑ e ∈ Q.edgeFinset, w e)).subset
    rintro x ⟨Q,_,_,rfl⟩; exact ⟨Q,rfl⟩
  have hTAin : (∑ e ∈ TA.edgeFinset, wA e) ∈ S := ⟨TA,hTAle,hTA,rfl⟩
  have hmin : ∀ x ∈ S, (∑ e ∈ TA.edgeFinset, wA e) ≤ x := by
    intro x hx
    obtain ⟨Q,hQle,hQ,rfl⟩ := hx
    let V : SimpleGraph Z := Q.map fa ⊔ TB.map fb
    letI : Fintype V.edgeSet := V.fintypeEdgeSet
    have hVtree : V.IsTree := trees_single_vertex_gluing A B r hu hi Q TB hQ hTB
    have hVle : V ≤ G := by
      apply sup_le
      · exact (SimpleGraph.map_monotone fa hQle).trans (SimpleGraph.map_comap_le fa G)
      · exact (SimpleGraph.map_monotone fb hTBle).trans (SimpleGraph.map_comap_le fb G)
    have cv : ∀ u v, V.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
      intro u v h
      change (Q.map fa).Adj u v ∨ (TB.map fb).Adj u v at h
      rcases h with h | h
      · obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj fa Q u v).mp h
        exact .inl ⟨x.2,y.2⟩
      · obtain ⟨x,y,_,rfl,rfl⟩ := (SimpleGraph.map_adj fb TB u v).mp h
        exact .inr ⟨x.2,y.2⟩
    have splitT := graph_weight_single_overlap_split_1390 T A B r hi ct w
    have splitV := graph_weight_single_overlap_split_1390 V A B r hi cv w
    have leftV : V.induce (↑A : Set Z) = Q := glued_restrictions_first_1390 A B r hi Q TB
    have rightV : V.induce (↑B : Set Z) = TB := glued_restrictions_second_1390 A B r hi Q TB
    have hVin : (∑ e ∈ V.edgeFinset, w e) ∈ U := by
      refine ⟨V,hVle,hVtree,?_⟩
      simp only [edge_weight_sum_eq_1390]
    have minV : mst_weight G w ≤ (∑ e ∈ V.edgeFinset, w e) :=
      csInf_le hUfin.bddBelow hVin
    rw [← hopt] at minV
    simp only [edge_weight_sum_eq_1390] at minV splitT splitV ⊢
    rw [leftV,rightV] at splitV
    rw [splitT,splitV] at minV
    linarith
  change (∑ e ∈ TA.edgeFinset, wA e) = sInf S
  exact le_antisymm (le_csInf ⟨_,hTAin⟩ hmin) (csInf_le hSfin.bddBelow hTAin)

theorem mst_single_vertex_overlap_factor_optimal {Z : Type*} [Fintype Z] [DecidableEq Z]
    (G T : SimpleGraph Z) (w : Sym2 Z → ℝ) (hle : T ≤ G) (ht : T.IsTree)
    (hopt : (∑ e ∈ T.edgeFinset, w e) = mst_weight G w)
    (A B : Finset Z) (r : Z) (hu : A ∪ B = Finset.univ) (hi : A ∩ B = {r})
    (cover : ∀ u v, G.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B)) :
    ((∑ e ∈ (T.induce (↑A : Set Z)).edgeFinset,
      w (e.map (Function.Embedding.subtype (· ∈ (↑A : Set Z))))) =
    mst_weight (G.induce (↑A : Set Z))
      (fun e => w (e.map (Function.Embedding.subtype (· ∈ (↑A : Set Z)))))) ∧
    ((∑ e ∈ (T.induce (↑B : Set Z)).edgeFinset,
      w (e.map (Function.Embedding.subtype (· ∈ (↑B : Set Z))))) =
    mst_weight (G.induce (↑B : Set Z))
      (fun e => w (e.map (Function.Embedding.subtype (· ∈ (↑B : Set Z)))))) := by
  refine ⟨mst_overlap_first_factor_optimal_1390 G T w hle ht hopt A B r hu hi cover, ?_⟩
  apply mst_overlap_first_factor_optimal_1390 G T w hle ht hopt B A r
  · simpa [Finset.union_comm] using hu
  · simpa [Finset.inter_comm] using hi
  · intro u v h
    exact (cover u v h).symm
