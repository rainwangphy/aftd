import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsFiveSparseCandidates
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeInterested
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_five_three_interested_mixed

Topic: fair_division   Node: e4e49a6c87a8

Provenance: original. Related work: OP-4106, subadditive_half_mms campaign, session 3. Derived here from the protected loss collision. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, and arXiv:2506.20317 Theorem 11 on two interested agents per good.

Five agents have normalized monotone subadditive real valuations on m indivisible goods. Each good has strictly positive singleton value for at most three agents. There is a complete allocation giving agents 0 and 1 at least half their respective four-way maximin shares and the remaining three agents at least half their respective five-way maximin shares.
-/

theorem subadditive_half_mms_five_three_interested_mixed {m : ℕ}
    (v : Fin 5 → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (sparse : ∀ z, (Finset.univ.filter fun i => 0 < v i {z}).card ≤ 3) :
    ∃ σ : Fin m → Fin 5, ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) (if i.val < 2 then 4 else 5) ≤
        v i (bundle_of σ i) := by
  classical
  let k (i : Fin 5) := if i.val < 2 then 4 else 5
  have best (i : Fin 5) : ∃ P : Fin m → Fin 5,
      ∀ j : Fin 5, (i.val < 2 → j.val < 4) →
        maximin_share (v i) (k i) ≤ v i (bundle_of P j) := by
    have ki : 0 < k i := by unfold k; split <;> decide
    have ke : k i ≤ 5 := by unfold k; split <;> decide
    have : NeZero (k i) := ⟨ki.ne'⟩
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin (k i) => ⨅ j, v i (bundle_of Q j))
    refine ⟨fun z => Fin.castLE ke (P z),fun j hj => ?_⟩
    let j' : Fin (k i) := ⟨j.val,by unfold k; split; · exact hj ‹_›
                                    exact j.isLt⟩
    have eq : bundle_of (fun z => Fin.castLE ke (P z)) j = bundle_of P j' := by
      ext z
      simp only [bundle_of,Finset.mem_filter]
      apply and_congr_right
      intro _
      exact ⟨fun e => by have h := congrArg Fin.val e; exact Fin.ext h,fun e => by rw [e]; rfl⟩
    unfold maximin_share
    rw [← hP,eq]
    exact ciInf_le (Finite.bddBelow_range _) j'
  choose P hp using best
  have zero (i : Fin 5) (S : Finset (Fin m)) (h : ∀ z ∈ S, ¬ 0 < v i {z}) : v i S ≤ 0 := by
    induction S using Finset.induction_on with
    | empty => exact (hv i).1.le
    | @insert z S _ ih =>
      have t := (hv i).2.2 {z} S
      rw [Finset.singleton_union] at t
      exact t.trans (add_nonpos (le_of_not_gt (h z (Finset.mem_insert_self _ _)))
        (ih (fun u q => h u (Finset.mem_insert_of_mem q))))
  have trim (i : Fin 5) (S : Finset (Fin m)) : v i S ≤ v i (S.filter fun z => 0 < v i {z}) := by
    have t := (hv i).2.2 (S.filter fun z => 0 < v i {z}) (S.filter fun z => ¬ 0 < v i {z})
    rw [Finset.filter_union_filter_not_eq] at t
    exact t.trans (add_le_of_nonpos_right (zero i _ (fun z h => (Finset.mem_filter.mp h).2)))
  let C (l : Fin 5 × Fin 5) := (bundle_of (P l.1) l.2).filter fun z => 0 < v l.1 {z}
  have sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))) := by
    intro i j k ne
    apply Finset.disjoint_left.mpr
    intro z h g
    have a : P i z = j := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have b : P i z = k := (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).2
    exact ne (a.symm.trans b)
  have small : ∀ z, (Finset.univ.filter fun l : Fin 5 × Fin 5 =>
      (l.1.val < 2 → l.2.val < 4) ∧ z ∈ C l).card ≤ 3 := by
    intro z
    refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) (sparse z)
    · intro l h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (Finset.mem_filter.mp h).2.2).2⟩
    rintro ⟨i,j⟩ h ⟨k,r⟩ t e
    change i=k at e
    subst k
    by_contra ne
    exact Finset.disjoint_left.mp (sep i (show j ≠ r from fun e => ne (Prod.ext rfl e)))
      (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp t).2.2
  obtain ⟨x,hx,σ,win⟩ := subadditive_half_mms_five_sparse_candidates v hv C sep small
  exact ⟨σ,fun i => (mul_le_mul_of_nonneg_left ((hp i (x i) (hx i)).trans (trim i _))
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans (win i)⟩
