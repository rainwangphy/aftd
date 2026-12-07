import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# water_filling_reserved_exception_mass

Topic: approximation   Node: 6621928de483

Provenance: helper lemma. Intermediate lemma for OP-2336 and the water-filling relaxation of arXiv:2611.30731, Sections 2–3.

Relative-size classification can send only a small mass of short jobs to the large-job pool if the exceptional jobs have little squared mass.
-/

open Finset
open scoped BigOperators Pointwise

theorem water_filling_reserved_exception_mass {n : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (m z : ℝ) (hm : 0 ≤ m) (hz : 0 < z)
    (D : Finset (Fin n))
    (hd : ∀ j ∈ D, (∑ k ∈ Iio j, p k) ≤ m*p j) :
    ∑ j ∈ D, p j ≤ (m+1)*z + (∑ j ∈ D, (p j)^2)/z := by
  classical
  let small := D.filter (fun j => p j ≤ z)
  let large := D.filter (fun j => ¬ p j ≤ z)
  have hsmall : ∑ j ∈ small, p j ≤ (m+1)*z := by
    by_cases h : small.Nonempty
    · let j := small.max' h
      have hj : j ∈ small := max'_mem _ _
      obtain ⟨hjD, hjz⟩ := mem_filter.mp hj
      have hjset : small ⊆ Iic j := fun k hk => mem_Iic.mpr (le_max' _ _ hk)
      have hprefix : ∑ k ∈ Iic j, p k = (∑ k ∈ Iio j, p k) + p j := by
        rw [← Iio_insert, sum_insert (by simp)]; ring
      calc
        _ ≤ ∑ k ∈ Iic j, p k := sum_le_sum_of_subset_of_nonneg hjset (fun k _ _ => hp k)
        _ ≤ _ := by rw [hprefix]; nlinarith [hd j hjD, mul_le_mul_of_nonneg_left hjz hm]
    · rw [not_nonempty_iff_eq_empty.mp h, sum_empty]
      positivity
  have hlarge : ∑ j ∈ large, p j ≤ (∑ j ∈ D, (p j)^2)/z := by
    rw [le_div_iff₀ hz, sum_mul]
    refine le_trans (sum_le_sum (g := fun i => (p i)^2) (fun j hj => ?_)) ?_
    · nlinarith [mul_nonneg (hp j) (show 0 ≤ p j-z by
          have := (mem_filter.mp hj).2; linarith)]
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ => sq_nonneg _)
  have hj := sum_filter_add_sum_filter_not D (fun j => p j ≤ z) p
  change (∑ j ∈ small, p j) + (∑ j ∈ large, p j) = _ at hj
  linarith
