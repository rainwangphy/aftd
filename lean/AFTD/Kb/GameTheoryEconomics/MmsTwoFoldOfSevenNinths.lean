import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubadditiveHalfMmsNineHalvesBenchmark
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation

/-!
# mms_two_fold_of_seven_ninths

Topic: fair_division   Node: ef2f5145a045

Provenance: helper lemma. OP-4106, IN-3127. For subadditive_half_mms_two_fold, see state/campaigns/subadditive_half_mms_two_fold.md. Compare the single allocation in arXiv:2612.31277 Lemma 3.1.

For normalized monotone subadditive real valuations of n agents on m goods, suppose a complete allocation leaves strictly fewer than 2n/9 agents below half of their n-way maximin share. Then one can give each agent a bundle worth at least half of that share, using every good at most twice.
-/

theorem mms_two_fold_of_seven_ninths (n m : ℕ)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (first : ∃ σ : Fin m → Fin n, 9 * (Finset.univ.filter fun i =>
      v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) n).card < 2*n) :
    ∃ S : Fin n → Finset (Fin m),
      (∀ i, (1/2:ℝ) * maximin_share (v i) n ≤ v i (S i)) ∧
      ∀ e, (Finset.univ.filter fun i => e ∈ S i).card ≤ 2 := by
  classical
  obtain ⟨σ,hσ⟩ := first
  let R := Finset.univ.filter fun i => v i (bundle_of σ i) < (1/2:ℝ)*maximin_share (v i) n
  have tail : ∃ τ : Fin m → Fin n, ∀ i ∈ R,
      (1/2:ℝ) * maximin_share (v i) n ≤ v i (bundle_of τ i) := by
    by_cases pos : 0 < R.card
    · let f : Fin R.card → Fin n := fun j => (R.equivFin.symm j).val
      obtain ⟨τ,ht⟩ := subadditive_half_mms_nine_halves_benchmark R.card m n pos hσ
        (fun j => v (f j)) (fun _ => hv _)
      refine ⟨fun e => f (τ e),fun i hi => ?_⟩
      let j := R.equivFin ⟨i,hi⟩
      have eq : f j = i := by simp [f,j]
      have h := ht j
      change (1/2:ℝ) * maximin_share (v (f j)) n ≤ v (f j) _ at h
      rw [eq] at h
      refine h.trans ((hv i).2.1.2 _ _ ?_)
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(congrArg f (Finset.mem_filter.mp he).2).trans eq⟩
    exact ⟨σ,fun _ hi => (pos (Finset.card_pos.mpr ⟨_,hi⟩)).elim⟩
  obtain ⟨τ,ht⟩ := tail
  let S i := if i ∈ R then bundle_of τ i else bundle_of σ i
  refine ⟨S,fun i => ?_,fun e => ?_⟩
  · by_cases hi : i ∈ R
    · simpa only [S, if_pos hi] using ht i hi
    rw [show S i = bundle_of σ i from if_neg hi]
    exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have sub : (Finset.univ.filter fun i => e ∈ S i) ⊆ {τ e, σ e} := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    unfold S at h
    split at h
    · exact Finset.mem_insert.mpr (.inl (Finset.mem_filter.mp h).2.symm)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2.symm))
  exact (Finset.card_le_card sub).trans (by simpa using Finset.card_insert_le (τ e) {σ e})
