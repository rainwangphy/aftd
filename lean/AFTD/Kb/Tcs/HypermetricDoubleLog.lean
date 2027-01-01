import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricRatio
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypermetric_double_log

Topic: combinatorics   Node: 2cf9a11c59e6

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For any positive-entry symmetric real matrix indexed by Fin n and any integer vector, twice the log hypermetric ratio equals twice the log diagonal contribution plus the sum of hᵢhⱼ log Pᵢⱼ over all ordered distinct pairs.
-/

open Finset in
theorem hypermetric_double_log {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) (hp : ∀ i j, 0 < P i j) (h : Fin n → ℤ) :
    2 * Real.log (hypermetric_ratio P h) =
      (∑ i, 2 * (↑((h i * (h i - 1)) / 2 : ℤ) : ℝ) * Real.log (P i i)) +
      ∑ i, ∑ j ∈ univ.erase i, (h i:ℝ) * h j * Real.log (P i j) := by
  let f := fun i j => (h i:ℝ) * h j * Real.log (P i j)
  have sym (i j) : f j i = f i j := by
    have e : P j i = P i j := by simpa using hP.apply i j
    unfold f
    rw [e,mul_comm (h j:ℝ)]
  have tri : (∑ i, ∑ j ∈ univ.erase i, f i j) = 2 * ∑ i, ∑ j ∈ Ioi i, f i j := by
    have split (i : Fin n) : (∑ j ∈ univ.erase i, f i j) =
        (∑ j ∈ Iio i, f i j) + ∑ j ∈ Ioi i, f i j := by
      rw [← sum_union (by
        refine disjoint_left.mpr (fun j hj hk => ?_)
        exact lt_asymm (mem_Iio.mp hj) (mem_Ioi.mp hk))]
      congr 1
      ext j
      simp only [mem_erase,mem_univ,and_true,mem_union,mem_Iio,mem_Ioi]
      exact ne_iff_lt_or_gt
    have rev : (∑ i, ∑ j ∈ Iio i, f i j) = ∑ i, ∑ j ∈ Ioi i, f i j := by
      have row (i : Fin n) : (∑ j ∈ Iio i, f i j) = ∑ j, if j < i then f j i else 0 := by
        rw [← sum_filter, show (univ.filter fun j => j < i) = Iio i by ext j; simp]
        exact sum_congr rfl fun _ _ => sym _ _
      simp_rw [row]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        rw [← sum_filter, show (univ.filter fun j => i < j) = Ioi i by ext j; simp]
    simp_rw [split]
    rw [sum_add_distrib, rev,two_mul]
  unfold hypermetric_ratio
  have nz (i j : Fin n) (m : ℤ) : P i j ^ m ≠ 0 := (zpow_pos (hp _ _) _).ne'
  have off (i : Fin n) : (∏ j ∈ Ioi i, (P i j)^(h i * h j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => nz _ _ _
  rw [Real.log_mul (prod_ne_zero_iff.mpr fun i _ => nz _ _ _)
    (prod_ne_zero_iff.mpr fun i _ => off i),
    Real.log_prod (fun i _ => nz _ _ _), Real.log_prod (fun i _ => off i),mul_add]
  have row (i : Fin n) : Real.log (∏ j ∈ Ioi i, (P i j)^(h i * h j)) =
      ∑ j ∈ Ioi i, f i j := by
    rw [Real.log_prod (fun j _ => nz _ _ _)]
    simp only [Real.log_zpow, Int.cast_mul, f]
  simp_rw [row]
  rw [← tri, mul_sum]
  simp only [f, Real.log_zpow, mul_assoc]
