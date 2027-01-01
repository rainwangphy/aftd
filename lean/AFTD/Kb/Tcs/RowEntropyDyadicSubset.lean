import AFTD.Prelude

/-!
# row_entropy_dyadic_subset

Topic: graphs   Node: e655d04b28bb

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. The normalized model tests the cofactor demands of two prime groups at every scale.

Let a family of positive real numbers x on an arbitrary type sum to one, with sum of x(i) log(2x(i)) converging to a nonnegative number. Let t be a positive upper bound. For a finite set S of natural numbers suppose each t/2^k for k in S occurs. Put D equal to the sum of 1/2^k over S and L equal to the sum of k/2^k. If D is positive and L log 2 ≤ D, then L log 2 ≤ D log(2/D).
-/

theorem row_entropy_dyadic_subset {ι : Type} (x : ι → ℝ)
    (hx : ∀ i, 0 < x i) (sx : HasSum x 1)
    {a : ℝ} (da : HasSum (fun i => x i * Real.log (2*x i)) a) (ha : 0 ≤ a)
    (t : ℝ) (ht : 0 < t) (hm : ∀ i, x i ≤ t)
    (S : Finset ℕ) (hit : ∀ k ∈ S, ∃ i, (2:ℝ)^k * x i = t) :
    let D := ∑ k ∈ S, (1:ℝ) / 2^k
    let L := ∑ k ∈ S, (k:ℝ) / 2^k
    0 < D → L * Real.log 2 ≤ D →
      L * Real.log 2 ≤ D * Real.log (2/D) := by
  classical
  intro D L hD hL
  choose f hf using hit
  let g (k : S) := f k.val k.property
  have he (k : S) : (2:ℝ)^k.val * x (g k) = t := hf k.val k.property
  have eq (k : S) : x (g k) = t / (2:ℝ)^k.val := by
    rw [eq_div_iff (by positivity), mul_comm]
    exact he k
  have inj : Function.Injective g := by
    intro k l h
    have hh := (he k).trans (he l).symm
    rw [h] at hh
    apply Subtype.ext
    exact (pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective
      (mul_right_cancel₀ (hx (g l)).ne' hh)
  let z (i : ι) := x i * Real.log (2*t) - x i * Real.log (2*x i)
  have hz (i : ι) : 0 ≤ z i := by
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by have := hx i; positivity)
      (mul_le_mul_of_nonneg_left (hm i) (by norm_num))) (hx i).le
  have sz : HasSum z (1 * Real.log (2*t) - a) := (sx.mul_right _).sub da
  have le (w : ι → ℝ) {W : ℝ} (hw : HasSum w W) (hn : ∀ i, 0 ≤ w i) :
      ∑ k : S, w (g k) ≤ W := by
    have hh := hw.summable.sum_le_tsum (Finset.univ.image g) (fun i _ => hn i)
    rwa [Finset.sum_image inj.injOn,hw.tsum_eq] at hh
  have m : t * D ≤ 1 := by
    calc
      _ = ∑ k : S, x (g k) := by
        dsimp only [D]
        rw [← Finset.sum_attach S, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [eq]; ring
      _ ≤ _ := le x sx fun i => (hx i).le
  have l : t * (L * Real.log 2) ≤ Real.log (2*t) := by
    calc
      _ = ∑ k : S, z (g k) := by
        dsimp only [L]
        rw [← Finset.sum_attach S, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        dsimp [z]
        have hn : 2*x (g k) = (2*t) / (2:ℝ)^k.val := by rw [eq]; ring
        rw [hn,Real.log_div (by positivity) (by positivity),Real.log_pow,eq]
        ring
      _ ≤ 1 * Real.log (2*t) - a := le z sz hz
      _ ≤ _ := by linarith only [ha]
  have hlog := Real.log_le_sub_one_of_pos (mul_pos ht hD)
  have id : Real.log (2*t) = Real.log (2/D) + Real.log (t*D) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  have hlow := mul_le_mul_of_nonneg_left (l.trans (id.le.trans
    (add_le_add le_rfl hlog))) hD.le
  linarith only [hlow, mul_nonneg (sub_nonneg.mpr m) (sub_nonneg.mpr hL)]
