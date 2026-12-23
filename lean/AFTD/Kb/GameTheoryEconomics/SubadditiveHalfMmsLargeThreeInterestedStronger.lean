import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsLargeSparseCandidates
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsThreeInterested
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# subadditive_half_mms_large_three_interested_stronger

Topic: fair_division   Node: 55d7b0800bd0

Provenance: original. Related work: OP-4106, subadditive_half_mms campaign, session 3. Derived here for the protected loss reduction. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. For related direct product stability see arXiv:1904.02595.

For every natural number q at least 6000, let q+1 agents have real valuations on the subsets of m indivisible goods. Each valuation is zero on the empty set, monotone and subadditive. Suppose every good has strictly positive singleton value for at most three agents. Then there is a complete allocation of the m goods giving every agent at least half that agent’s maximin share computed with q bundles.
-/

theorem subadditive_half_mms_large_three_interested_stronger {m : ℕ} (q : ℕ) (hq : 6000 ≤ q)
    (v : Fin (q+1) → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (sparse : ∀ z, (Finset.univ.filter fun i => 0 < v i {z}).card ≤ 3) :
    ∃ σ : Fin m → Fin (q+1), ∀ i,
      (1 / 2 : ℝ) * maximin_share (v i) q ≤
        v i (bundle_of σ i) := by
  classical
  haveI : NeZero q := ⟨by omega⟩
  have best (i : Fin (q+1)) : ∃ P : Fin m → Fin (q+1),
      ∀ j : Fin (q+1), (j.val < q) →
        maximin_share (v i) q ≤ v i (bundle_of P j) := by
    have ke : q ≤ q+1 := by omega
    obtain ⟨P,hP⟩ := exists_eq_ciSup_of_finite
      (f := fun Q : Fin m → Fin q => ⨅ j, v i (bundle_of Q j))
    refine ⟨fun z => Fin.castLE ke (P z),fun j hj => ?_⟩
    let j' : Fin q := ⟨j.val,hj⟩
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
  have zero (i : Fin (q+1)) (S : Finset (Fin m)) (h : ∀ z ∈ S, ¬ 0 < v i {z}) : v i S ≤ 0 := by
    induction S using Finset.induction_on with
    | empty => exact (hv i).1.le
    | @insert z S _ ih =>
      have t := (hv i).2.2 {z} S
      rw [Finset.singleton_union] at t
      exact t.trans (add_nonpos (le_of_not_gt (h z (Finset.mem_insert_self _ _)))
        (ih (fun u q => h u (Finset.mem_insert_of_mem q))))
  have trim (i : Fin (q+1)) (S : Finset (Fin m)) : v i S ≤ v i (S.filter fun z => 0 < v i {z}) := by
    have t := (hv i).2.2 (S.filter fun z => 0 < v i {z}) (S.filter fun z => ¬ 0 < v i {z})
    rw [Finset.filter_union_filter_not_eq] at t
    exact t.trans (add_le_of_nonpos_right (zero i _ (fun z h => (Finset.mem_filter.mp h).2)))
  let C (l : Fin (q+1) × Fin (q+1)) := (bundle_of (P l.1) l.2).filter fun z => 0 < v l.1 {z}
  have sep : ∀ i, Pairwise (fun j k => Disjoint (C (i,j)) (C (i,k))) := by
    intro i j k ne
    apply Finset.disjoint_left.mpr
    intro z h g
    have a : P i z = j := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    have b : P i z = k := (Finset.mem_filter.mp (Finset.mem_filter.mp g).1).2
    exact ne (a.symm.trans b)
  have small : ∀ z, (Finset.univ.filter fun l : Fin (q+1) × Fin (q+1) =>
      l.2.val < q ∧ z ∈ C l).card ≤ 3 := by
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
  obtain ⟨x,hx,σ,win⟩ := subadditive_half_mms_large_sparse_candidates q hq v hv C sep small
  exact ⟨σ,fun i => (mul_le_mul_of_nonneg_left ((hp i (x i) (hx i)).trans (trim i _))
    (by norm_num : (0 : ℝ) ≤ 1/2)).trans (win i)⟩
