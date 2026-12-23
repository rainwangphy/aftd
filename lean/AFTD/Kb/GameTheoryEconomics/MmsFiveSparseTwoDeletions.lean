import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseProtectedChoice
import AFTD.Kb.GameTheoryEconomics.MmsFiveProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_five_sparse_two_deletions

Topic: fair_division   Node: 3c15b54df882

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here from the protected loss collision. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, and arXiv:2506.20317 Theorem 11 on two interested agents per good.

For five agents with five pairwise disjoint classes per agent, omit the last class of agents 0 and 1. Suppose the remaining classes have monotone self-dual winning rules on a finite ground set, and each good belongs to at most three remaining classes. Then there is a choice of one remaining class per agent and pairwise disjoint sets winning for all five chosen classes.
-/

theorem mms_five_sparse_two_deletions {α : Type} [Fintype α] [DecidableEq α]
    (C : Fin 5 × Fin 5 → Finset α) (U : Fin 5 × Fin 5 → Finset α → Prop)
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (dual : ∀ l : Fin 5 × Fin 5, (l.1.val < 2 → l.2.val < 4) → mms_self_dual (C l) (U l))
    (small : ∀ z, (Finset.univ.filter fun l : Fin 5 × Fin 5 =>
      (l.1.val < 2 → l.2.val < 4) ∧ z ∈ C l).card ≤ 3) :
    ∃ x : Fin 5 → Fin 5, (∀ i, i.val < 2 → (x i).val < 4) ∧
      ∃ X : Fin 5 → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (i,x i) (X i) := by
  let active (i : Fin 5) := Finset.univ.filter fun j : Fin 5 => i.val < 2 → j.val < 4
  have hit : ∀ f : (Fin 5 → Fin 5) → Fin 5,
      ∃ x y : Fin 5 → Fin 5, (∀ j, x j ∈ active j) ∧ (∀ j, y j ∈ active j) ∧
        ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
          ∀ j, j ≠ i → j ≠ finRotate 5 i → x j ≠ y j := by
    simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using
      mms_five_protected_loss_collision
  have sm : ∀ z, (Finset.univ.filter fun l : Fin 5 × Fin 5 =>
      l.2 ∈ active l.1 ∧ z ∈ C l).card ≤ 3 := by
    simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using small
  obtain ⟨x,h,X,d,w⟩ := mms_sparse_protected_choice 5 C U active sep
    (fun l a => dual l (Finset.mem_filter.mp a).2) sm (finRotate 5)
    (finRotate 5).injective (by decide) hit
  exact ⟨x,fun i => (Finset.mem_filter.mp (h i)).2,X,d,w⟩
