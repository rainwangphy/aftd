import AFTD.Prelude

/-!
# row_entropy_power_lower

Topic: graphs   Node: 8d12dce80ddb

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Let positive real weights x on an arbitrary type sum to one. If the sum of x(i) log(2x(i)) converges to a nonnegative real number, then for each real s > 1 the sum X of x(i)^s exists and 2 ≤ 2^s X.
-/

theorem row_entropy_power_lower {ι : Type} (x : ι → ℝ)
    (hx : ∀ i, 0 < x i) (sx : HasSum x 1)
    {d : ℝ} (hd : HasSum (fun i => x i * Real.log (2*x i)) d) (hd' : 0 ≤ d)
    {s : ℝ} (hs : 1 < s) :
    ∃ X : ℝ, HasSum (fun i => x i ^ s) X ∧ 2 ≤ (2:ℝ)^s * X := by
  have hx1 (i : ι) : x i ≤ 1 := by
    have he := sx.summable.le_tsum i (fun j _ => (hx j).le)
    rwa [sx.tsum_eq] at he
  have hsum : Summable (fun i => x i ^ s) := by
    apply Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (hx i).le _) _ sx.summable
    intro i
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (hx i) (hx1 i) hs.le
  refine ⟨_,hsum.hasSum,?_⟩
  have hle (i : ι) : 2*x i + (2*(s-1)) * (x i * Real.log (2*x i)) ≤
      (2:ℝ)^s * x i ^ s := by
    have h2 : 0 < 2*x i := mul_pos (by norm_num) (hx i)
    have h := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (Real.log (2*x i) * (s-1))) h2.le
    rw [← Real.rpow_def_of_pos h2] at h
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (hx i).le]
    have he : (2*x i) ^ s = (2*x i) * (2*x i) ^ (s-1) := by
      rw [mul_comm (2*x i), ← Real.rpow_add_one h2.ne',sub_add_cancel]
    rw [he]
    linarith only [h]
  have h := hasSum_le hle ((sx.mul_left 2).add (hd.mul_left (2*(s-1))))
    (hsum.hasSum.mul_left ((2:ℝ)^s))
  linarith only [h,mul_nonneg (sub_nonneg.mpr hs.le) hd']
