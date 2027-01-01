import AFTD.Prelude
import AFTD.Kb.Tcs.SumWeightedLogTwoCaps

/-!
# truncated_log_sum_max_bound

Topic: graphs   Node: cc23f9eb9da9

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Suppose nonnegative weights on a finite type sum to one. Their maximum at i is bounded by u between one half and nine tenths inclusive. Then the sum of each weight times the log of the larger of that weight and a tenth is at most u log u + (1−u) log(1−u).
-/

theorem truncated_log_sum_max_bound {ι : Type} [Fintype ι] (w : ι → ℝ) (i : ι)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hm : ∀ j, w j ≤ w i)
    {u : ℝ} (hu : 1/2 ≤ u) (hu' : u ≤ 9/10) (h : w i ≤ u) :
    ∑ j, w j * Real.log (max (w j) (1/10)) ≤ u * Real.log u + (1-u) * Real.log (1-u) := by
  classical
  let b := max (w i) (1/2)
  have hl : 1/2 ≤ b := le_max_right _ _
  have hb : b ≤ u := max_le h hu
  have hi : w i ≤ b := le_max_left _ _
  have ho (j : ι) (hj : j ≠ i) : max (w j) (1/10) ≤ 1 - b := by
    apply max_le _ (by linarith)
    have hsum : w j + w i ≤ 1 := by
      rw [← hs]
      have hsub : ({j,i} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      simpa only [Finset.sum_pair hj] using
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hw z))
    dsimp [b]
    rcases le_total (w i) (1/2) with ht | ht
    · rw [max_eq_right ht]
      linarith [hm j]
    rw [max_eq_left ht]
    linarith
  have bound := sum_weighted_log_two_caps w (fun j => max (w j) (1/10)) i hw hs
    (fun _ => lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    (u:=b) (v:=1-b) (by linarith) (by linarith) hi (max_le hi (by linarith)) ho
  refine bound.trans ?_
  have hle := Real.binEntropy_strictAntiOn.antitoneOn
    (show b ∈ Set.Icc (2:ℝ)⁻¹ 1 by constructor <;> linarith)
    (show u ∈ Set.Icc (2:ℝ)⁻¹ 1 by constructor <;> linarith) hb
  simp only [Real.binEntropy, Real.log_inv] at hle
  linarith only [hle]
