import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsNineHalvesBenchmark

/-!
# subadditive_half_mms_two_fold_of_seven_ninths

Topic: fair_division   Node: 89066488ef36

Provenance: helper lemma. OP-4106, IN-3057. Intermediate step toward two uses of each good in state/campaigns/subadditive_one_quarter_mms.md. See the fixed-sample comparison in arXiv:2612.31277 §3.1 and the mixed comparison in mms_seventh_auction.

For n positive and m arbitrary, suppose n agents have normalized monotone subadditive real valuations on the subsets of m goods. If some complete allocation gives more than seven ninths of the agents at least half of their n-way maximin share, there is a choice of one bundle per agent worth at least half their n-way share with each good in at most two chosen bundles.
-/

set_option maxHeartbeats 1500000

open Finset in
theorem subadditive_half_mms_two_fold_of_seven_ninths (n m : ℕ) (_hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (first : ∃ σ : Fin m → Fin n, 9 * (univ.filter fun i =>
      v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) n).card < 2*n) :
    ∃ S : Fin n → Finset (Fin m),
      (∀ i, (1/2:ℝ) * maximin_share (v i) n ≤ v i (S i)) ∧
      ∀ e, (univ.filter fun i => e ∈ S i).card ≤ 2 := by
  classical
  obtain ⟨σ,hσ⟩ := first
  let R := univ.filter fun i => v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) n
  have tail : ∃ A : Fin R.card → Finset (Fin m),
      (∀ j, (1/2:ℝ) * maximin_share (v (R.equivFin.symm j)) n ≤ v (R.equivFin.symm j) (A j)) ∧
      ∀ e, (univ.filter fun j => e ∈ A j).card ≤ 1 := by
    by_cases pos : 0 < R.card
    · obtain ⟨τ,ok⟩ := subadditive_half_mms_nine_halves_benchmark R.card m n pos hσ
        (fun j => v (R.equivFin.symm j)) (fun _ => hv _)
      refine ⟨bundle_of τ,ok,fun e => card_le_one.mpr fun i hi j hj => ?_⟩
      exact (mem_filter.mp (mem_filter.mp hi).2).2.symm.trans (mem_filter.mp (mem_filter.mp hj).2).2
    refine ⟨fun _ => ∅, fun j => (pos (Nat.zero_lt_of_lt j.isLt)).elim, ?_⟩
    simp
  obtain ⟨A,hA,card⟩ := tail
  let S (i) := if hi : i ∈ R then A (R.equivFin ⟨i,hi⟩) else bundle_of σ i
  refine ⟨S,fun i => ?_,fun e => ?_⟩
  · by_cases hi : i ∈ R
    · simpa [S,hi] using hA (R.equivFin ⟨i,hi⟩)
    · rw [show S i = bundle_of σ i from dif_neg hi]
      exact le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  let f : Fin R.card → Fin n := fun j => (R.equivFin.symm j).val
  let V := (univ.filter fun j => e ∈ A j).image f
  have sub : (univ.filter fun i => e ∈ S i) ⊆ insert (σ e) V := by
    intro i hi
    have h := (mem_filter.mp hi).2
    by_cases ir : i ∈ R
    · refine mem_insert_of_mem (mem_image.mpr ⟨R.equivFin ⟨i,ir⟩,
        mem_filter.mpr ⟨mem_univ _,by simpa [S,ir] using h⟩,by simp [f]⟩)
    simp only [S,dif_neg ir] at h
    exact mem_insert.mpr (.inl (mem_filter.mp h).2.symm)
  exact (card_le_card sub).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (card e)) 1))
