import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindContentionMarkedFamilyUpper
import AFTD.Kb.Tcs.WeightedPowersetInclusionByCount
import AFTD.Kb.Tcs.ExchangeableCountInclusion
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue

/-!
# prior_blind_contention_marked_count_upper

Topic: online_algorithms   Node: 5fc9c776f0dc

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

A marked count-law certificate with t−1 conditional inclusion moments and t unconditional inclusion moments gives an upper bound on the actual marginal-only selector guarantee.
-/

open Finset

theorem prior_blind_contention_marked_count_upper (N k t : ℕ) (hk : k≤ N+1) (ht₁ : 1≤ t)
    (p : ℝ) (hp : 0<p) (hp₁ : p≤ 1) (hcap : ((N+1:ℕ):ℝ)*p≤ k)
    (b q : ℕ → ℝ) (hq : ∀ j,0≤ q j) (hdom : ∀ j,p*q j≤ b j)
    (hb : ∀ j, j≤ N → j≤ t → exchangeable_count_inclusion N j b=p^j)
    (hm : ∀ j, j≤ N → j<t → exchangeable_count_inclusion N j q=p^j) :
    prior_blind_uniform_contention_value t k≤
      (∑ h∈range (N+2),((N+1).choose h:ℝ)*(q (h-1)*(min k h:ℕ)))/((N+1:ℕ):ℝ) := by
  classical
  let w := fun R : Finset (Fin (N+1)) => q (R.card-1)
  have allRows (i : Fin (N+1)) : ∃ μ : Finset (Fin (N+1)) → ℝ, (∀ R,0≤ μ R) ∧ (∑ R,μ R)=1 ∧
      (∀ J : Finset (Fin (N+1)), J.card≤ t → (∑ R ∈ univ.filter (fun R => J⊆R),μ R)=p^J.card) ∧
      ∀ R : Finset (Fin (N+1)), i∈R → μ R=p*w R := by
    let U := univ.erase i
    let μ := fun R : Finset (Fin (N+1)) => if i∈R then p*q (R.card-1) else b R.card-p*q R.card
    have hU : U.card=N := by simp [U]
    have notU : i∉U := notMem_erase _ _
    have separate (F : Finset (Fin (N+1)) → ℝ) : (∑ R,F R)=∑ S∈U.powerset,(F S+F (insert i S)) := by
      have full : insert i U=univ := insert_erase (mem_univ _)
      calc
        _ = ∑ R∈(insert i U).powerset,F R := by simp [full]
        _ = _ := by rw [sum_powerset_insert notU,sum_add_distrib]
    have joint (J : Finset (Fin (N+1))) (ht : J.card≤ t) :
        (∑ R∈univ.filter (fun R => J⊆R),μ R)=p^J.card := by
      rw [sum_filter,separate]
      by_cases hit : i∈J
      · let J' := J.erase i
        have hsub : J'⊆U := fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1,mem_univ _⟩
        have card : J'.card+1=J.card := card_erase_add_one hit
        have row (S : Finset (Fin (N+1))) (hS : S∈U.powerset) :
            (if J⊆S then μ S else 0)+(if J⊆insert i S then μ (insert i S) else 0)=
            p*(if J'⊆S then q S.card else 0) := by
          have no : i∉S := fun h => notU ((mem_powerset.mp hS) h)
          have bad : ¬J⊆S := fun hs => no (hs hit)
          have hsub_iff : J⊆insert i S ↔ J'⊆S := by
            constructor
            · intro hs a ha
              exact (mem_insert.mp (hs (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
            · intro hs a ha
              by_cases h : a=i
              · exact mem_insert.mpr (Or.inl h)
              · exact mem_insert_of_mem (hs (mem_erase.mpr ⟨h,ha⟩))
          by_cases h : J'⊆S
          · simp [bad,hsub_iff.mpr h,h,μ,no,card_insert_of_notMem no]
          · rw [if_neg bad,if_neg (mt hsub_iff.mp h),if_neg h]; ring
        rw [sum_congr rfl row,← mul_sum,weighted_powerset_inclusion_by_count U J' hsub q,hU]
        have hjN : J'.card≤ N := (card_le_card hsub).trans_eq hU
        rw [hm _ hjN (by omega),← card,pow_succ,mul_comm]
      · have hsub : J⊆U := fun a ha => mem_erase.mpr ⟨fun h => hit (h ▸ ha),mem_univ _⟩
        have row (S : Finset (Fin (N+1))) (hS : S∈U.powerset) :
            (if J⊆S then μ S else 0)+(if J⊆insert i S then μ (insert i S) else 0)=
            (if J⊆S then b S.card else 0) := by
          have no : i∉S := fun h => notU ((mem_powerset.mp hS) h)
          have hsub_iff : J⊆insert i S ↔ J⊆S := by
            constructor
            · intro hs a ha
              exact (mem_insert.mp (hs ha)).resolve_left (fun e => hit (e ▸ ha))
            · intro hs a ha; exact mem_insert_of_mem (hs ha)
          by_cases h : J⊆S
          · simp [h,hsub_iff.mpr h,μ,no,card_insert_of_notMem no]
          · simp only [if_neg h,if_neg (mt hsub_iff.mp h),add_zero]
        rw [sum_congr rfl row,weighted_powerset_inclusion_by_count U J hsub b,hU,
          hb _ ((card_le_card hsub).trans_eq hU) ht]
    refine ⟨μ,?_,?_,joint,?_⟩
    · intro R; dsimp only [μ]; split_ifs
      · exact mul_nonneg hp.le (hq _)
      · exact sub_nonneg.mpr (hdom _)
    · simpa using joint ∅ (by simp)
    · intro R h; exact if_pos h
  have bound := prior_blind_contention_marked_family_upper (N+1) k t (by omega) hk ht₁ p hp hp₁ hcap w (fun R => hq _) allRows
  have total : (∑ R : Finset (Fin (N+1)),w R*(min k R.card:ℕ))=
      ∑ h∈range (N+2),((N+1).choose h:ℝ)*(q (h-1)*(min k h:ℕ)) := by
    have h := sum_powerset (univ:Finset (Fin (N+1))) (fun R => q (R.card-1)*(min k R.card:ℕ))
    simp only [powerset_univ,card_univ,Fintype.card_fin] at h
    rw [h]
    apply sum_congr rfl
    intro j _
    simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_powersetCard j (univ:Finset (Fin (N+1))) (fun a => q (a-1)*(min k a:ℕ))
  rwa [total] at bound
