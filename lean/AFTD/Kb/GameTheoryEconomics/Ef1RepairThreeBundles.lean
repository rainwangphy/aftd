import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1ThreeBalancedLoads
import AFTD.Kb.Tcs.C

/-!
# ef1_repair_three_bundles

Topic: fair_division   Node: 47d319bc4965

Provenance: helper lemma. OP-3600, arXiv:2612.18859 Section 3. Three candidate repairs, experiment 66417.

Given an initial bundle X, a good h in X, and any globally most valuable good e for a nonnegative valuation, construct three candidate bundles. Together they contain each good once, every member of X once more and e once more. Each contains h or e, differs from X on at most (m+10)/3 goods, and can cover its value deficit to any other candidate by one good outside itself.
-/

namespace RepairRows
open Finset
variable {m : ℕ}

private theorem separated {Q : Finset (Fin m)} {B : Fin 3 → Finset (Fin m)}
    (bo : ∀ f : Fin m → ℝ, ∑ i, ∑ x ∈ B i, f x = ∑ x ∈ Q, f x)
    {i j : Fin 3} (hne : i ≠ j) {x} (hx : x ∈ B j) : x ∉ B i := by
  intro hi
  have t := bo (fun y => if y = x then 1 else 0)
  simp only [Fin.sum_univ_three, sum_ite_eq'] at t
  fin_cases i <;> fin_cases j <;> simp_all only [Fin.isValue, Fin.reduceFinMk, ne_eq,
    not_true_eq_false, if_true] <;> split_ifs at t <;> simp_all <;> norm_num at *

private theorem initial {X : Finset (Fin m)} {h e : Fin m} (hh : h ∈ X)
    {v : Fin m → ℝ} (hv : ∀ x, 0 ≤ v x) (he : ∀ x, v x ≤ v e) :
    ∃ (R : Fin 3 → Finset (Fin m)) (P : Finset (Fin m)),
      P ⊆ X ∧ (∀ i, P ⊆ R i) ∧
      (∀ i, Disjoint (R i) ((Xᶜ).erase e)) ∧
      (∀ i, e ∈ R i \ P ∨ h ∈ R i \ P) ∧
      (∀ i, (symmDiff X (R i)).card ≤ 2) ∧
      (∀ f : Fin m → ℝ, (∑ i, ∑ x ∈ R i, f x) - (∑ x ∈ P, f x) +
        (∑ x ∈ (Xᶜ).erase e, f x) = (∑ x, f x) + (∑ x ∈ X, f x) + f e) ∧
      ∀ i j, (∑ x ∈ R j, v x) ≤ (∑ x ∈ R i, v x) ∨
        ∃ x, x ∉ R i ∧ x ∉ (Xᶜ).erase e ∧
          (∑ y ∈ R j, v y) - (∑ y ∈ R i, v y) ≤ v x := by
  by_cases ex : e ∈ X
  · refine ⟨fun _ => X, X.erase e,erase_subset _ _,fun _ => erase_subset _ _,
      ?_,fun _ => Or.inl (by simp [ex]),?_,?_,fun _ _ => Or.inl le_rfl⟩
    · intro i
      exact disjoint_left.mpr fun _ hx ht => mem_compl.mp (mem_erase.mp ht).2 hx
    · simp
    · intro f
      have nt : e ∉ Xᶜ := by simp [ex]
      rw [erase_eq_of_notMem nt, Fin.sum_univ_three]
      linarith only [sum_erase_add _ f ex, sum_add_sum_compl X f]
  · let R : Fin 3 → Finset (Fin m) := ![insert e (X.erase h),insert e X,X]
    have eh : e ≠ h := by rintro rfl; contradiction
    have e0 : e ∉ X.erase h := fun hx => ex (mem_of_mem_erase hx)
    have h0 : h ∉ (Xᶜ).erase e := fun hx => mem_compl.mp (mem_erase.mp hx).2 hh
    refine ⟨R,X.erase h,erase_subset _ _,?_,?_,?_,?_,?_,?_⟩
    · intro i
      fin_cases i <;> simp [R, subset_insert, erase_subset, (erase_subset h X).trans (subset_insert e X)]
    · intro i
      apply disjoint_left.mpr
      intro x hx hy
      obtain ⟨ne,hx'⟩ := mem_erase.mp hy
      have nx := mem_compl.mp hx'
      fin_cases i <;> simp [R,ne,nx] at hx
    · intro i
      fin_cases i <;> simp [R, ex, hh]
    · intro i
      apply le_trans (b := (insert e ({h} : Finset _)).card)
      · apply card_le_card
        intro x hx
        fin_cases i <;> simp [R, mem_symmDiff] at hx ⊢ <;> grind
      · simp [eh]
    · intro f
      simp only [Fin.sum_univ_three, R, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, sum_insert e0, sum_insert ex]
      linarith only [sum_erase_add _ f (show e ∈ Xᶜ by simp [ex]),sum_add_sum_compl X f]
    · have t := sum_erase_add X v hh
      have a := he h
      have b := hv h
      have c := hv e
      intro i j
      have three (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases three i with rfl|rfl|rfl <;> rcases three j with rfl|rfl|rfl <;>
        simp only [R, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          sum_insert e0, sum_insert ex] <;> try (left; linarith)
      · exact Or.inr ⟨h,by simp [Ne.symm eh],h0,by linarith⟩
      · exact Or.inr ⟨e,ex,by simp,by linarith⟩
      · exact Or.inr ⟨e,ex,by simp,by linarith⟩

end RepairRows

theorem ef1_repair_three_bundles {m : ℕ} (X : Finset (Fin m)) (h e : Fin m)
    (hh : h ∈ X) (v : Fin m → ℝ) (hv : ∀ x, 0 ≤ v x) (he : ∀ x, v x ≤ v e) :
    ∃ S : Fin 3 → Finset (Fin m),
      (∀ f : Fin m → ℝ, ∑ i, ∑ x ∈ S i, f x =
        (∑ x, f x) + (∑ x ∈ X, f x) + f e) ∧
      (∀ i, e ∈ S i ∨ h ∈ S i) ∧
      (∀ i, 3 * (symmDiff X (S i)).card ≤ m + 10) ∧
      ∀ i j, (∑ x ∈ S i, v x) < (∑ x ∈ S j, v x) →
        ∃ x, x ∉ S i ∧ (∑ y ∈ S j, v y) - (∑ y ∈ S i, v y) ≤ v x := by
  classical
  obtain ⟨R,P,px,pr,rq,rh,rc,ro,rd⟩ := RepairRows.initial hh hv he
  let Q := (Xᶜ).erase e
  obtain ⟨A,ap,ao,ac,ad⟩ := ef1_three_balanced_loads P v hv (fun i => -∑ x ∈ R i, v x)
  let W i := R i \ A i
  obtain ⟨B,bq,bo,bc,bd⟩ := ef1_three_balanced_loads Q v hv (fun i => ∑ x ∈ W i, v x)
  have ar (i) : A i ⊆ R i := (ap i).trans (pr i)
  have wo (f : Fin m → ℝ) (i) : ∑ x ∈ W i, f x = (∑ x ∈ R i, f x) - ∑ x ∈ A i, f x :=
    eq_sub_of_add_eq (Finset.sum_sdiff (ar i))
  have so (f : Fin m → ℝ) (i) : ∑ x ∈ W i ∪ B i, f x =
      (∑ x ∈ W i, f x) + ∑ x ∈ B i, f x :=
    Finset.sum_union ((rq i).mono Finset.sdiff_subset (bq i))
  refine ⟨fun i => W i ∪ B i,?_,?_,?_,?_⟩
  · intro f
    simp only [so,wo,Finset.sum_add_distrib,Finset.sum_sub_distrib,ao,bo]
    exact ro f
  · intro i
    have t (x) (hx : x ∈ R i \ P) : x ∈ W i ∪ B i :=
      Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_sdiff.mp hx).1,fun ha => (Finset.mem_sdiff.mp hx).2 (ap i ha)⟩)
    exact (rh i).imp (t _) (t _)
  · intro i
    have sub : symmDiff X (W i ∪ B i) ⊆ symmDiff X (R i) ∪ A i ∪ B i := by
      intro x
      simp only [Finset.mem_symmDiff,Finset.mem_union,W,Finset.mem_sdiff]
      tauto
    have t := Finset.card_le_card sub
    have t₁ := Finset.card_union_le (symmDiff X (R i) ∪ A i) (B i)
    have t₂ := Finset.card_union_le (symmDiff X (R i)) (A i)
    have u := Finset.card_le_card px
    have z : Q.card ≤ m - X.card := by
      simpa [Finset.card_compl] using Finset.card_le_card (Finset.erase_subset e Xᶜ)
    have y : X.card ≤ m := by simpa using Finset.card_le_univ X
    have := ac i
    have := bc i
    have := rc i
    change 3 * (symmDiff X (W i ∪ B i)).card ≤ m + 10
    omega
  · intro i j lt
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
    simp only [so] at lt ⊢
    rcases bd i j with t | ⟨x,hx,t⟩
    · rcases ad j i with u | ⟨x,hx,u⟩
      · rcases rd i j with r | ⟨x,hx,hq,r⟩
        · linarith only [t,u,wo v i,wo v j,r,lt]
        · exact ⟨x,fun h' => (Finset.mem_union.mp h').elim
            (fun h'' => hx (Finset.mem_sdiff.mp h'').1) (fun h'' => hq (bq i h'')),
            by linarith only [t,u,wo v i,wo v j,r]⟩
      · exact ⟨x,fun h' => (Finset.mem_union.mp h').elim
          (fun hw => (Finset.mem_sdiff.mp hw).2 hx)
          (fun hb => Finset.disjoint_left.mp (rq i) (ar i hx) (bq i hb)),
          by linarith only [t,u,wo v i,wo v j]⟩
    · exact ⟨x,fun h' => (Finset.mem_union.mp h').elim
        (fun hw => Finset.disjoint_left.mp (rq i) (Finset.mem_sdiff.mp hw).1 (bq j hx))
        (RepairRows.separated bo ne hx),t⟩
