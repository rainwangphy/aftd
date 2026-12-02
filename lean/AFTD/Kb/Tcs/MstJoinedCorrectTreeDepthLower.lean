import AFTD.Prelude
import AFTD.Kb.Tcs.MstOptimalComparisonDepth
import AFTD.Kb.Tcs.ComparisonProductRelationsDirectSumWithoutFeasibility
import AFTD.Kb.Tcs.ComparisonTreeMapOutputs
import AFTD.Kb.Tcs.SeparatedLabelledWeightsExtend
import AFTD.Kb.Tcs.MstComparisonTreeCorrectOpenInterval
import AFTD.Kb.Tcs.MstOverlapEmbeddedFactorOptimal
import AFTD.Kb.Tcs.MstWeightCongrEdges
import AFTD.Kb.Tcs.JoinedGraphFactors
import AFTD.Kb.Tcs.IntervalLabelledWeightsExist
import AFTD.Kb.Tcs.TreeSingleVertexOverlapInducedTrees
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.ComparisonDecisionTreeDepth
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.MstComparisonTreeCorrect

/-!
# mst_joined_correct_tree_depth_lower

Topic: algorithms   Node: d925ed1fc062

Provenance: helper lemma. Helper for OP-2680, arXiv:2611.40522, Corollary 4; the separated-band direct-sum argument for two potentially different factors.

For two connected finite simple graphs embedded with exactly one shared root and covering a joined graph, with concatenated edge labels compatible with the embeddings, every correct minimum-spanning-tree comparison tree on the joined graph has depth at least the sum of the optimal comparison depths of the two factors.
-/

open scoped Classical
open Finset

private lemma tree_overlap_embedded_factor_isTree_1390 {X Z : Type*}
    [Fintype X] [Fintype Z] [DecidableEq X] [DecidableEq Z]
    (T : SimpleGraph Z) (ht : T.IsTree) (A B : Finset Z) (r : Z)
    (hu : A ∪ B = Finset.univ) (hi : A ∩ B = {r})
    (cover : ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B))
    (f : X ↪ Z) (image : Set.range f = (↑A : Set Z)) : (T.comap f).IsTree := by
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
  have hT : (T.induce (↑A : Set Z)).comap e = T.comap f := by
    ext x y
    change T.Adj (e x).val (e y).val ↔ T.Adj (f x) (f y)
    simp only [he]
  have part := (tree_single_vertex_overlap_induced_trees T ht A B r hu hi cover).1
  have part' : ((T.induce (↑A : Set Z)).comap e).IsTree :=
    (SimpleGraph.Iso.comap e (T.induce (↑A : Set Z))).isTree_iff.mpr part
  rw [hT] at part'
  exact part'

theorem mst_joined_correct_tree_depth_lower {n1 n2 N a b : ℕ}
    (G1 : SimpleGraph (Fin n1)) (G2 : SimpleGraph (Fin n2))
    (labels1 : Fin a ≃ G1.edgeSet) (labels2 : Fin b ≃ G2.edgeSet)
    (f : Fin n1 ↪ Fin N) (g : Fin n2 ↪ Fin N) (r : Fin N)
    (root1 : Fin n1) (root2 : Fin n2) (hr1 : f root1 = r) (hr2 : g root2 = r)
    (overlap : ∀ x y, f x = g y → f x = r)
    (coverV : ∀ z, (∃ x, f x = z) ∨ (∃ y, g y = z))
    (hc1 : G1.Connected) (hc2 : G2.Connected)
    (labels : Fin (a+b) ≃ (G1.map f ⊔ G2.map g).edgeSet)
    (lab1 : ∀ i, (labels (Fin.castAdd b i)).val = (labels1 i).val.map f)
    (lab2 : ∀ j, (labels (Fin.natAdd a j)).val = (labels2 j).val.map g)
    (t : ComparisonDecisionTree (a+b) (SimpleGraph (Fin N)))
    (correct : mst_comparison_tree_correct (G1.map f ⊔ G2.map g) labels t) :
    mst_optimal_comparison_depth G1 labels1 + mst_optimal_comparison_depth G2 labels2 ≤
      comparison_decision_tree_depth t := by
  classical
  let H : SimpleGraph (Fin N) := G1.map f ⊔ G2.map g
  let A : Finset (Fin N) := Finset.univ.image f
  let B : Finset (Fin N) := Finset.univ.image g
  have memA (z : Fin N) : z ∈ A ↔ ∃ x, f x = z := by simp [A]
  have memB (z : Fin N) : z ∈ B ↔ ∃ x, g x = z := by simp [B]
  have imageA : Set.range f = (↑A : Set (Fin N)) := by
    ext z; exact (memA z).symm
  have imageB : Set.range g = (↑B : Set (Fin N)) := by
    ext z; exact (memB z).symm
  have hu : A ∪ B = Finset.univ := by
    ext z
    simp only [Finset.mem_union,Finset.mem_univ,iff_true]
    rcases coverV z with ⟨x,hx⟩ | ⟨y,hy⟩
    · exact .inl ((memA z).mpr ⟨x,hx⟩)
    · exact .inr ((memB z).mpr ⟨y,hy⟩)
  have hi : A ∩ B = {r} := by
    ext z
    simp only [Finset.mem_inter,Finset.mem_singleton]
    constructor
    · rintro ⟨ha,hb⟩
      obtain ⟨x,hx⟩ := (memA z).mp ha
      obtain ⟨y,hy⟩ := (memB z).mp hb
      exact hx.symm.trans (overlap x y (hx.trans hy.symm))
    · intro hz
      subst z
      exact ⟨(memA r).mpr ⟨root1,hr1⟩,(memB r).mpr ⟨root2,hr2⟩⟩
  have hcover : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) := by
    intro u v h
    change (G1.map f).Adj u v ∨ (G2.map g).Adj u v at h
    rcases h with h | h
    · obtain ⟨x,y,_,hx,hy⟩ := (SimpleGraph.map_adj f G1 u v).mp h
      exact .inl ⟨(memA u).mpr ⟨x,hx⟩,(memA v).mpr ⟨y,hy⟩⟩
    · obtain ⟨x,y,_,hx,hy⟩ := (SimpleGraph.map_adj g G2 u v).mp h
      exact .inr ⟨(memB u).mpr ⟨x,hx⟩,(memB v).mpr ⟨y,hy⟩⟩
  let X := {w : Sym2 (Fin n1) → ℝ // Function.Injective (fun i => w (labels1 i).val) ∧
    ∀ i, 0 < w (labels1 i).val ∧ w (labels1 i).val < 1}
  let Y := {w : Sym2 (Fin n2) → ℝ // Function.Injective (fun i => w (labels2 i).val) ∧
    ∀ i, 1 < w (labels2 i).val ∧ w (labels2 i).val < 2}
  obtain ⟨wx,hx1,hx2⟩ := interval_labelled_weights_exist G1 labels1 0 1 (by norm_num)
  obtain ⟨wy,hy1,hy2⟩ := interval_labelled_weights_exist G2 labels2 1 2 (by norm_num)
  letI : Nonempty X := ⟨⟨wx,hx1,hx2⟩⟩
  letI : Nonempty Y := ⟨⟨wy,hy1,hy2⟩⟩
  let u : X → Fin a → ℝ := fun x i => x.val (labels1 i).val
  let v : Y → Fin b → ℝ := fun y i => y.val (labels2 i).val
  let P : X → SimpleGraph (Fin n1) → Prop := fun x Q =>
    Q ≤ G1 ∧ Q.IsTree ∧ (∑ e ∈ Q.edgeFinset, x.val e) = mst_weight G1 x.val
  let Q : Y → SimpleGraph (Fin n2) → Prop := fun y R =>
    R ≤ G2 ∧ R.IsTree ∧ (∑ e ∈ R.edgeFinset, y.val e) = mst_weight G2 y.val
  have sep : ∀ x y i j, u x i < v y j := by
    intro x y i j
    exact (x.property.2 i).2.trans (y.property.2 j).1
  have lb1 : ∀ q : ComparisonDecisionTree a (SimpleGraph (Fin n1)),
      (∀ x, P x (comparison_decision_tree_eval (u x) q)) →
      mst_optimal_comparison_depth G1 labels1 ≤ comparison_decision_tree_depth q := by
    intro q hq
    apply Nat.sInf_le
    refine ⟨q,?_,rfl⟩
    apply (mst_comparison_tree_correct_open_interval G1 hc1 labels1 q 0 1 (by norm_num)).mpr
    intro w hinj hw
    exact hq ⟨w,hinj,hw⟩
  have lb2 : ∀ q : ComparisonDecisionTree b (SimpleGraph (Fin n2)),
      (∀ y, Q y (comparison_decision_tree_eval (v y) q)) →
      mst_optimal_comparison_depth G2 labels2 ≤ comparison_decision_tree_depth q := by
    intro q hq
    apply Nat.sInf_le
    refine ⟨q,?_,rfl⟩
    apply (mst_comparison_tree_correct_open_interval G2 hc2 labels2 q 1 2 (by norm_num)).mpr
    intro w hinj hw
    exact hq ⟨w,hinj,hw⟩
  obtain ⟨q,hd,heval⟩ := comparison_tree_map_outputs (fun T => (T.comap f,T.comap g)) t
  have hcorrect : ∀ x y,
      P x (comparison_decision_tree_eval (Fin.addCases (u x) (v y)) q).1 ∧
      Q y (comparison_decision_tree_eval (Fin.addCases (u x) (v y)) q).2 := by
    intro x y
    obtain ⟨w,hw,hinj⟩ := separated_labelled_weights_extend H labels (u x) (v y)
      x.property.1 y.property.1 (sep x y)
    have hv : (fun i => w (labels i).val) = Fin.addCases (u x) (v y) := funext hw
    let T := comparison_decision_tree_eval (Fin.addCases (u x) (v y)) t
    have ht : T ≤ H ∧ T.IsTree ∧ (∑ e ∈ T.edgeFinset, w e) = mst_weight H w := by
      have h := correct w hinj
      rw [hv] at h
      exact h
    have ct : ∀ u v, T.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) :=
      fun u v h => hcover u v (ht.1 h)
    have htf := tree_overlap_embedded_factor_isTree_1390 T ht.2.1 A B r hu hi ct f imageA
    have htg := tree_overlap_embedded_factor_isTree_1390 T ht.2.1 B A r
      (by simpa [Finset.union_comm] using hu) (by simpa [Finset.inter_comm] using hi)
      (fun u v h => (ct u v h).symm) g imageB
    have mf := mst_overlap_embedded_factor_optimal H T w ht.1 ht.2.1 ht.2.2 A B r hu hi hcover f imageA
    have mg := mst_overlap_embedded_factor_optimal H T w ht.1 ht.2.1 ht.2.2 B A r
      (by simpa [Finset.union_comm] using hu) (by simpa [Finset.inter_comm] using hi)
      (fun u v h => (hcover u v h).symm) g imageB
    have hfactors := joined_graph_factors G1 G2 f g r overlap
    have hlef : T.comap f ≤ G1 := by
      have h := SimpleGraph.comap_monotone f ht.1
      exact hfactors.1 ▸ h
    have hleg : T.comap g ≤ G2 := by
      have h := SimpleGraph.comap_monotone g ht.1
      exact hfactors.2 ▸ h
    have same1 : ∀ e ∈ G1.edgeSet, w (e.map f) = x.val e := by
      intro e he
      let i := labels1.symm ⟨e,he⟩
      have h := hw (Fin.castAdd b i)
      rw [lab1 i] at h
      simpa [u,i] using h
    have same2 : ∀ e ∈ G2.edgeSet, w (e.map g) = y.val e := by
      intro e he
      let i := labels2.symm ⟨e,he⟩
      have h := hw (Fin.natAdd a i)
      rw [lab2 i] at h
      simpa [v,i] using h
    have sum1 : (∑ e ∈ (T.comap f).edgeFinset, w (e.map f)) =
        ∑ e ∈ (T.comap f).edgeFinset, x.val e := by
      apply Finset.sum_congr rfl
      intro e he
      exact same1 e ((SimpleGraph.edgeSet_mono hlef) ((SimpleGraph.mem_edgeFinset).mp he))
    have sum2 : (∑ e ∈ (T.comap g).edgeFinset, w (e.map g)) =
        ∑ e ∈ (T.comap g).edgeFinset, y.val e := by
      apply Finset.sum_congr rfl
      intro e he
      exact same2 e ((SimpleGraph.edgeSet_mono hleg) ((SimpleGraph.mem_edgeFinset).mp he))
    have min1 : (∑ e ∈ (T.comap f).edgeFinset, x.val e) = mst_weight G1 x.val := by
      rw [hfactors.1, mst_weight_congr_edges G1 _ x.val same1, sum1] at mf
      exact mf
    have min2 : (∑ e ∈ (T.comap g).edgeFinset, y.val e) = mst_weight G2 y.val := by
      rw [hfactors.2, mst_weight_congr_edges G2 _ y.val same2, sum2] at mg
      exact mg
    rw [heval]
    exact ⟨⟨hlef,htf,min1⟩,⟨hleg,htg,min2⟩⟩
  have lower := comparison_product_relations_direct_sum_without_feasibility u v P Q sep
    (mst_optimal_comparison_depth G1 labels1) (mst_optimal_comparison_depth G2 labels2) lb1 lb2 q hcorrect
  simpa [hd] using lower
