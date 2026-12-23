import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSparseProtectedChoice
import AFTD.Kb.GameTheoryEconomics.MmsLargeProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_large_sparse_one_deletion_each

Topic: fair_division   Node: e8a1f24d558b

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here for the protected loss reduction. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. For related direct product stability see arXiv:1904.02595.

Let q be at least 6000. For q+1 agents with q+1 pairwise disjoint classes per agent, omit the last class of each agent. Suppose the remaining classes have monotone self-dual winning rules on a finite ground set and each good belongs to at most three remaining classes. Then there is a choice of one remaining class per agent and pairwise disjoint sets winning for all chosen classes.
-/

theorem mms_large_sparse_one_deletion_each {α : Type} [Fintype α] [DecidableEq α] (q : ℕ) (hq : 6000 ≤ q)
    (C : Fin (q+1) × Fin (q+1) → Finset α) (U : Fin (q+1) × Fin (q+1) → Finset α → Prop)
    (sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))))
    (dual : ∀ l : Fin (q+1) × Fin (q+1), l.2.val < q → mms_self_dual (C l) (U l))
    (small : ∀ z, (Finset.univ.filter fun l : Fin (q+1) × Fin (q+1) =>
      l.2.val < q ∧ z ∈ C l).card ≤ 3) :
    ∃ x : Fin (q+1) → Fin (q+1), (∀ i, (x i).val < q) ∧
      ∃ X : Fin (q+1) → Finset α,
      Pairwise (fun i j => Disjoint (X i) (X j)) ∧ ∀ i, U (i,x i) (X i) := by
  let active (_i : Fin (q+1)) := Finset.univ.filter fun j : Fin (q+1) => j.val < q
  have cyc : ∀ i, finRotate (q+1) (finRotate (q+1) i) ≠ i := by
    intro i e
    have r := coe_finRotate i
    have r' := coe_finRotate (finRotate q.succ i)
    rw [e] at r'
    simp only [Fin.ext_iff, Fin.val_last] at r r'
    split at r <;> split at r' <;> omega
  have pre (h : Fin (q+1)) : ∃ i, i ≠ h ∧ finRotate (q+1) i = h := by
    obtain ⟨i,e⟩ := (finRotate (q+1)).surjective h
    refine ⟨i,fun v => cyc i ?_,e⟩
    rw [show finRotate (q+1) i = i from e.trans v.symm, e,v]
  have hit : ∀ f : (Fin (q+1) → Fin (q+1)) → Fin (q+1),
      ∃ x y : Fin (q+1) → Fin (q+1), (∀ j, x j ∈ active j) ∧ (∀ j, y j ∈ active j) ∧
        ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
          ∀ j, j ≠ i → j ≠ finRotate (q+1) i → x j ≠ y j := by
    intro f
    let ext (x : Fin (q+1) → Fin q) (j) := (x j).castSucc
    have ok (x : Fin (q+1) → Fin q) (j) : ext x j ∈ active j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(x j).isLt⟩
    obtain ⟨x,y,i,e,r,eq,sep⟩ :=
      mms_large_protected_loss_collision q hq _ pre (fun x => f (ext x))
    exact ⟨ext x,ext y,ok x,ok y,i,e,r,congrArg Fin.castSucc eq,fun j ne np z =>
      sep j ne np (Fin.ext (congrArg (@Fin.val (q+1)) z))⟩
  have sm : ∀ z, (Finset.univ.filter fun l : Fin (q+1) × Fin (q+1) =>
      l.2 ∈ active l.1 ∧ z ∈ C l).card ≤ 3 := by
    simpa only [active,Finset.mem_filter,Finset.mem_univ,true_and] using small
  obtain ⟨x,h,X,d,w⟩ := mms_sparse_protected_choice (q+1) C U active sep
    (fun l a => dual l (Finset.mem_filter.mp a).2) sm (finRotate (q+1))
    (finRotate (q+1)).injective cyc hit
  exact ⟨x,fun i => (Finset.mem_filter.mp (h i)).2,X,d,w⟩
