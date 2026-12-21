import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepPoly
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.ColoringIsCoveredPair

/-!
# coloring_profile_indep_recurrence

Topic: information   Node: 1f32a1cc17e6

Provenance: helper lemma. Step toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For a finite profile F and real z, the independence polynomial of its covered graph evaluated at −z extends to a function W of symbol subsets A, with W(∅)=1. Adding a symbol x outside A gives W(A) minus z times W of the symbols in A that share no row with x.
-/

theorem coloring_profile_indep_recurrence
    {q : ℕ} (F : Finset (Finset (Fin q))) (z : ℝ) :
    let G := coloring_profile_covered_graph F
    letI : DecidableRel G.Adj := Classical.decRel _
    ∃ W : Finset (Fin q) → ℝ, W Finset.univ = (graph_indep_poly G).eval (-z) ∧
      W ∅ = 1 ∧ ∀ (A : Finset (Fin q)) (x : Fin q), x ∉ A →
        W (insert x A) = W A - z * W (A \ (F.filter (fun I => x ∈ I)).biUnion id) := by
  classical
  intro G
  let H (A : Finset (Fin q)) := A.powerset.filter (fun T : Finset (Fin q) => G.IsIndepSet T)
  let W (A : Finset (Fin q)) := ∑ T ∈ H A, (-z)^T.card
  refine ⟨W,?_,?_,?_⟩
  · have hm (T) (_ : T ∈ H Finset.univ) :
        T.card ∈ Finset.range (Fintype.card (Fin q)+1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ T))
    unfold W
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) hm]
    simp only [graph_indep_poly, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun n _ => ?_
    have he : (H Finset.univ).filter (fun T => T.card = n) = G.indepSetFinset n := by
      ext T
      simp [H,SimpleGraph.isNIndepSet_iff]
    rw [he]
    calc
      _ = ∑ _T ∈ G.indepSetFinset n, (-z)^n := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(SimpleGraph.mem_indepSetFinset_iff.mp hT).card_eq]
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  · have h0 : H ∅ = {∅} := by
      ext T
      simp [H,SimpleGraph.isIndepSet_iff,Set.Pairwise]
      rintro rfl; simp
    simp [W,h0]
  intro A x hx
  let N := (F.filter (fun I => x ∈ I)).biUnion id
  have hN (y : Fin q) (hy : y ∈ A) : y ∈ N ↔ G.Adj x y := by
    have hxy : x ≠ y := by rintro rfl; contradiction
    simp [N,G,coloring_profile_covered_graph,hxy,coloring_is_covered_pair,and_assoc]
  have he (T : Finset (Fin q)) (hT : T ⊆ A) :
      insert x T ∈ H (insert x A) ↔ T ∈ H (A \ N) := by
    simp only [H,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨_,hi⟩
      refine ⟨fun y hy => Finset.mem_sdiff.mpr ⟨hT hy,fun hn => ?_⟩,?_⟩
      · have hne : x ≠ y := by rintro rfl; exact hx (hT hy)
        exact hi (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hy) hne ((hN y (hT hy)).mp hn)
      exact fun y hy w hw => hi (Finset.mem_insert_of_mem hy) (Finset.mem_insert_of_mem hw)
    · rintro ⟨ht,hi⟩
      have hno (y) (hy : y ∈ T) : ¬G.Adj x y :=
        fun h => (Finset.mem_sdiff.mp (ht hy)).2 ((hN y (hT hy)).mpr h)
      refine ⟨Finset.insert_subset_insert x hT,?_⟩
      intro y hy w hw hne hE
      rcases Finset.mem_insert.mp hy with rfl | hyT <;>
        rcases Finset.mem_insert.mp hw with rfl | hwT
      · exact hne rfl
      · exact hno w hwT hE
      · exact hno y hyT hE.symm
      · exact hi hyT hwT hne hE
  have heq : H (insert x A) = H A ∪ (H (A \ N)).image (insert x) := by
    ext T
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨hs,hi⟩ := Finset.mem_filter.mp h
      have ht := Finset.mem_powerset.mp hs
      by_cases hxT : x ∈ T
      · have hsub : T.erase x ⊆ A := fun y hy =>
          (Finset.mem_insert.mp (ht (Finset.mem_of_mem_erase hy))).resolve_left (Finset.mem_erase.mp hy).1
        exact Or.inr ⟨_,(he _ hsub).mp (by rw [Finset.insert_erase hxT]; exact h), Finset.insert_erase hxT⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun y hy =>
          (Finset.mem_insert.mp (ht hy)).resolve_left (by rintro rfl; contradiction)),hi⟩)
    · rintro (h | ⟨U,hU,rfl⟩)
      · obtain ⟨hs,hi⟩ := Finset.mem_filter.mp h
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.mem_powerset.mp hs).trans (Finset.subset_insert ..)),hi⟩
      · exact (he U ((Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1).trans Finset.sdiff_subset)).mpr hU
  have hdis : Disjoint (H A) ((H (A \ N)).image (insert x)) := by
    apply Finset.disjoint_left.mpr
    intro T hT h
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp h
    exact hx ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) (Finset.mem_insert_self ..))
  have ho (T) (hT : T ∈ H (A \ N)) : x ∉ T :=
    fun h => hx (Finset.mem_sdiff.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1) h)).1
  have hin : Set.InjOn (insert x) (↑(H (A \ N)) : Set (Finset (Fin q))) := by
    intro T hT U hU h
    simpa [ho T hT, ho U hU] using congrArg (fun J : Finset (Fin q) => J.erase x) h
  unfold W
  rw [heq,Finset.sum_union hdis,Finset.sum_image hin,sub_eq_add_neg,← neg_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.card_insert_of_notMem (ho T hT),pow_succ']
