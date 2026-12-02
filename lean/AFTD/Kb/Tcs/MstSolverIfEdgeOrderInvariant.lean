import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonTreeSolvesOrderInvariantRelation
import AFTD.Kb.Tcs.MstComparisonTreeCorrect
import AFTD.Kb.Tcs.MstWeight
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval

/-!
# mst_solver_if_edge_order_invariant

Topic: algorithms   Node: d7204ee90b66

Provenance: helper lemma. Helper for OP-2680, https://arxiv.org/abs/2611.40522.

A finite connected labelled graph admits a correct minimum-spanning-tree comparison tree if optimality of each spanning tree is preserved by changes in edge weights that preserve their pairwise order.
-/

open scoped Classical in
theorem mst_solver_if_edge_order_invariant {n m : ℕ}
    (G : SimpleGraph (Fin n)) (edges : Fin m ≃ G.edgeSet) (hG : G.Connected)
    (horder : ∀ (T : SimpleGraph (Fin n)), T ≤ G → T.IsTree →
      ∀ (w v : Sym2 (Fin n) → ℝ),
      (∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, (w e < w f ↔ v e < v f)) →
      ((∑ e ∈ T.edgeFinset, w e) = mst_weight G w) →
      ((∑ e ∈ T.edgeFinset, v e) = mst_weight G v)) :
    ∃ t : ComparisonDecisionTree m (SimpleGraph (Fin n)), mst_comparison_tree_correct G edges t := by
  classical
  let extW (x : Fin m → ℝ) (e : Sym2 (Fin n)) : ℝ :=
    if h : e ∈ G.edgeSet then x (edges.symm ⟨e,h⟩) else 0
  have hval (x : Fin m → ℝ) (i : Fin m) : extW x (edges i).val = x i := by
    simp [extW]
  have hext (x : Fin m → ℝ) (e : Sym2 (Fin n)) (he : e ∈ G.edgeSet) :
      extW x e = x (edges.symm ⟨e,he⟩) := by simp [extW, he]
  let R (x : Fin m → ℝ) (T : SimpleGraph (Fin n)) : Prop :=
    T ≤ G ∧ T.IsTree ∧ (∑ e ∈ T.edgeFinset, extW x e) = mst_weight G (extW x)
  have hselect : ∀ u ∈ (Set.univ : Set (Fin m → ℝ)), ∃ T, R u T := by
    intro u hu
    let S : Set ℝ := {z | ∃ T : SimpleGraph (Fin n), ∃ _ : T ≤ G, ∃ _ : T.IsTree,
      (∑ e ∈ T.edgeFinset, extW u e) = z}
    have hsfin : S.Finite := by
      apply (Set.finite_range (fun T : SimpleGraph (Fin n) => ∑ e ∈ T.edgeFinset, extW u e)).subset
      rintro z ⟨T,_,_,rfl⟩
      exact ⟨T,rfl⟩
    obtain ⟨T,hTG,hT⟩ := hG.exists_isTree_le
    have hs : S.Nonempty := ⟨_,T,hTG,hT,rfl⟩
    obtain ⟨Q,hQG,hQ,hQmin⟩ := hs.csInf_mem hsfin
    refine ⟨Q,hQG,hQ,?_⟩
    exact hQmin
  have hstable : ∀ u ∈ (Set.univ : Set (Fin m → ℝ)), ∀ v ∈ (Set.univ : Set (Fin m → ℝ)), ∀ T,
      (∀ i j, u i < u j ↔ v i < v j) → R u T → R v T := by
    intro u hu v hv T hcmp ⟨hle, ht, hopt⟩
    refine ⟨hle,ht,horder T hle ht (extW u) (extW v) ?_ hopt⟩
    intro e he f hf
    rw [hext u e he,hext u f hf,hext v e he,hext v f hf]
    exact hcmp _ _
  obtain ⟨t,ht⟩ := comparison_tree_solves_order_invariant_relation Set.univ R hselect hstable
  refine ⟨t,?_⟩
  intro w hw
  let x : Fin m → ℝ := fun i => w (edges i).val
  have hx := ht x (Set.mem_univ _)
  obtain ⟨hle,htree,hopt⟩ := hx
  refine ⟨hle,htree,horder _ hle htree (extW x) w ?_ hopt⟩
  have hwext : ∀ e ∈ G.edgeSet, extW x e = w e := by
    intro e he
    rw [hext x e he]
    simp [x]
  intro e he f hf
  rw [hwext e he,hwext f hf]
