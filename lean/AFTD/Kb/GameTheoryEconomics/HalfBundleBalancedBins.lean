import AFTD.Prelude

/-!
# half_bundle_balanced_bins

Topic: fair_division   Node: 90111f661b4e

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

Assign a finite family of nonnegative real weights to a positive number of bins so each item is at least the difference between its bin load and every other bin load.
-/

open Finset

theorem half_bundle_balanced_bins
    {I : Type} (R : Finset I) (t : I → ℝ) (k : ℕ)
    (hk : 0 < k) (ht : ∀ i ∈ R, 0 ≤ t i) :
    ∃ f : I → Fin k, ∀ i ∈ R, ∀ j : Fin k,
      (∑ a ∈ R with f a = f i, t a) ≤ (∑ a ∈ R with f a = j, t a) + t i := by
  classical
  revert ht
  refine Finset.strongInductionOn R ?_
  intro R ih ht
  by_cases hR : R.Nonempty
  · obtain ⟨m,hm,hmin⟩ := exists_min_image R t hR
    obtain ⟨f,hf⟩ := ih (R.erase m) (erase_ssubset hm)
      (fun i hi => ht i (mem_of_mem_erase hi))
    let old (j : Fin k) := ∑ a ∈ R.erase m with f a = j, t a
    obtain ⟨q,_,hq⟩ := exists_min_image univ old ⟨⟨0,hk⟩,mem_univ _⟩
    let g (i : I) := if i = m then q else f i
    have eq (j : Fin k) : (∑ a ∈ R with g a = j, t a) =
        (if q = j then t m else 0) + old j := by
      rw [sum_filter, ← add_sum_erase R _ hm]
      apply congrArg₂ (· + ·)
      · simp [g]
      · unfold old
        rw [sum_filter]
        refine sum_congr rfl fun a ha => ?_
        rw [show g a = f a from if_neg (mem_erase.mp ha).1]
    refine ⟨g, ?_⟩
    intro i hi j
    rw [eq,eq]
    have hn : 0 ≤ (if q = j then t m else 0) := by
      split
      · exact ht m hm
      · exact le_rfl
    by_cases he : q = g i
    · rw [← he, if_pos rfl]
      linarith only [hq j (mem_univ j), hmin i hi, hn]
    · have him : i ≠ m := by
        intro h
        apply he
        simp [g,h]
      have hgi : g i = f i := if_neg him
      have hprev : old (f i) ≤ old j + t i := hf i (mem_erase.mpr ⟨him,hi⟩) j
      rw [if_neg he,hgi]
      linarith only [hprev,hn]
  · exact ⟨fun _ => ⟨0,hk⟩,fun i hi => False.elim (hR ⟨i,hi⟩)⟩
