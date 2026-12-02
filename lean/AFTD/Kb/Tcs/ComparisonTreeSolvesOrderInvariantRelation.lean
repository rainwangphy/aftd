import AFTD.Prelude
import AFTD.Kb.Tcs.ComparisonDecisionTreeEval
import AFTD.Kb.Tcs.ComparisonDecisionTree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# comparison_tree_solves_order_invariant_relation

Topic: algorithms   Node: 52611c2ef108

Provenance: helper lemma. Helper for OP-2680, https://arxiv.org/abs/2611.40522.

If every allowed input has a valid answer and valid answers persist between inputs with identical pairwise comparisons, a finite comparison decision tree solves the relation on all allowed inputs.
-/

theorem comparison_tree_solves_order_invariant_relation
    {m : ℕ} {β : Type} [Nonempty β] (U : Set (Fin m → ℝ))
    (R : (Fin m → ℝ) → β → Prop)
    (hselect : ∀ u ∈ U, ∃ b, R u b)
    (hstable : ∀ u ∈ U, ∀ v ∈ U, ∀ b,
      (∀ i j, u i < u j ↔ v i < v j) → R u b → R v b) :
    ∃ t : ComparisonDecisionTree m β, ∀ v ∈ U, R v (comparison_decision_tree_eval v t) := by
  classical
  have aux : ∀ (L : List (Fin m × Fin m)) (S : Set (Fin m → ℝ)), S ⊆ U →
      (∀ u ∈ S, ∀ v ∈ S, ∀ i j, (i,j) ∉ L → (u i < u j ↔ v i < v j)) →
      ∃ t : ComparisonDecisionTree m β, ∀ v ∈ S, R v (comparison_decision_tree_eval v t) := by
    intro L
    induction L with
    | nil =>
      intro S hsub h
      by_cases hs : S.Nonempty
      · obtain ⟨u, hu⟩ := hs
        obtain ⟨b, hb⟩ := hselect u (hsub hu)
        refine ⟨.leaf b, ?_⟩
        intro v hv
        simp only [comparison_decision_tree_eval]
        exact hstable u (hsub hu) v (hsub hv) b (by intro i j; exact h u hu v hv i j (by simp)) hb
      · refine ⟨.leaf (Classical.choice inferInstance), ?_⟩
        intro v hv
        exact (hs ⟨v, hv⟩).elim
    | cons p L ih =>
      intro S hsub h
      let S₁ := {v ∈ S | v p.1 < v p.2}
      let S₂ := {v ∈ S | ¬ v p.1 < v p.2}
      have h₁ : ∀ u ∈ S₁, ∀ v ∈ S₁, ∀ i j, (i,j) ∉ L → (u i < u j ↔ v i < v j) := by
        intro u hu v hv i j hij
        by_cases hp : (i,j) = p
        · cases p with
          | mk a b =>
            simp only [Prod.mk.injEq] at hp
            rcases hp with ⟨rfl,rfl⟩
            exact iff_of_true hu.2 hv.2
        · exact h u hu.1 v hv.1 i j (by simp [hp, hij])
      have h₂ : ∀ u ∈ S₂, ∀ v ∈ S₂, ∀ i j, (i,j) ∉ L → (u i < u j ↔ v i < v j) := by
        intro u hu v hv i j hij
        by_cases hp : (i,j) = p
        · cases p with
          | mk a b =>
            simp only [Prod.mk.injEq] at hp
            rcases hp with ⟨rfl,rfl⟩
            exact iff_of_false hu.2 hv.2
        · exact h u hu.1 v hv.1 i j (by simp [hp, hij])
      obtain ⟨t₁, ht₁⟩ := ih S₁ (fun _ hv => hsub hv.1) h₁
      obtain ⟨t₂, ht₂⟩ := ih S₂ (fun _ hv => hsub hv.1) h₂
      refine ⟨.branch p.1 p.2 t₁ t₂, ?_⟩
      intro v hv
      by_cases hcmp : v p.1 < v p.2
      · simpa [comparison_decision_tree_eval, hcmp] using ht₁ v ⟨hv,hcmp⟩
      · simpa [comparison_decision_tree_eval, hcmp] using ht₂ v ⟨hv,hcmp⟩
  let L : List (Fin m × Fin m) := Finset.univ.toList
  have h : ∀ u ∈ U, ∀ v ∈ U, ∀ i j, (i,j) ∉ L → (u i < u j ↔ v i < v j) := by
    intro u hu v hv i j hij
    exact (hij (by simp [L])).elim
  exact aux L U (fun _ h => h) h
