import AFTD.Prelude

/-!
# sum_weighted_log_two_caps

Topic: graphs   Node: c330189458c6

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

On a finite index type let w be nonnegative real weights summing to one and let d be positive real values. At a distinguished index i assume both the weight and value are at most u. At every other index assume the value is at most v where 0 < v ≤ u. The weighted sum of log d is at most u log u + (1−u) log v.
-/

theorem sum_weighted_log_two_caps {ι : Type} [Fintype ι] (w d : ι → ℝ) (i : ι)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hd : ∀ j, 0 < d j)
    {u v : ℝ} (hv : 0 < v) (hvu : v ≤ u)
    (hi : w i ≤ u) (hi' : d i ≤ u) (ho : ∀ j, j ≠ i → d j ≤ v) :
    ∑ j, w j * Real.log (d j) ≤ u * Real.log u + (1-u) * Real.log v := by
  classical
  let S := (Finset.univ : Finset ι).erase i
  have hrest : ∑ j ∈ S, w j = 1 - w i := by
    have h := Finset.sum_erase_add (Finset.univ : Finset ι) w (Finset.mem_univ i)
    rw [hs] at h
    exact eq_sub_of_add_eq h
  have hterm := mul_le_mul_of_nonneg_left (Real.log_le_log (hd i) hi') (hw i)
  have hsum : ∑ j ∈ S, w j * Real.log (d j) ≤ ∑ j ∈ S, w j * Real.log v := by
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hd j) (ho j (Finset.mem_erase.mp hj).1)) (hw j)
  rw [← Finset.sum_mul,hrest] at hsum
  rw [← Finset.sum_erase_add (Finset.univ : Finset ι) (fun j => w j * Real.log (d j)) (Finset.mem_univ i)]
  change (∑ j ∈ S, w j * Real.log (d j)) + w i * Real.log (d i) ≤ _
  linarith only [hsum,hterm,mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr (Real.log_le_log hv hvu))]
