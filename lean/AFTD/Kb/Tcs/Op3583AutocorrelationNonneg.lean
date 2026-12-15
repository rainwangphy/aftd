import AFTD.Prelude

/-!
# op3583_autocorrelation_nonneg

Topic: combinatorics   Node: 1ab8478770e4

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

For v supported through m ≤ p the symmetric cosine sum of its autocorrelation is nonnegative at every real angle.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_autocorrelation_nonneg (θ : ℝ) (p m : ℕ) (hm : m ≤ p)
    (v : ℕ → ℝ) (hv : ∀ i > m, v i = 0) :
    let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
    0 ≤ 2*(∑ l ∈ range (p+1), g l * Real.cos (l*θ)) - g 0 := by
  let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
  let F := fun i j : ℕ => v i * v j * Real.cos (j*θ-i*θ)
  let H := fun i j => if i ≤ j then F i j else (0:ℝ)
  let S := range (m+1)
  have hu : (∑ l ∈ range (p+1), g l * Real.cos (l*θ)) = ∑ i ∈ S, ∑ j ∈ S, H i j := by
    simp only [g,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hset : S.filter (fun j => i ≤ j) = Ico i (m+1) := by ext j; simp [S,and_comm]
    unfold H
    rw [← sum_filter,hset,sum_Ico_eq_sum_range]
    symm
    trans ∑ l ∈ range (m+1-i), v i*v (i+l)*Real.cos (l*θ)
    · apply sum_congr rfl
      intro l _
      simp only [F,Nat.cast_add,add_mul,add_sub_cancel_left]
    apply sum_subset (range_mono (by omega))
    intro l _ hl
    simp only [mem_range,not_lt] at hl
    rw [hv (i+l) (by omega),mul_zero,zero_mul]
  have he (i j : ℕ) : H i j + H j i = F i j + if i = j then v i*v i else 0 := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [H,h.le,not_le.mpr h,h.ne]
    · simp [H,F]
    · have ht := Real.cos_neg (i*θ-j*θ)
      rw [neg_sub] at ht
      simp [H,h.le,not_le.mpr h,h.ne',F,ht,mul_comm (v j) (v i)]
  have hd : 2*(∑ i ∈ S, ∑ j ∈ S, H i j) - g 0 = ∑ i ∈ S, ∑ j ∈ S, F i j := by
    have hs : (∑ j ∈ S, ∑ i ∈ S, H i j) = ∑ i ∈ S, ∑ j ∈ S, H i j := sum_comm
    rw [two_mul]
    conv_lhs =>
      lhs
      rhs
      rw [← hs]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib,he,sum_add_distrib]
    have hsum : (∑ i ∈ S, ∑ j ∈ S, if i = j then v i*v i else 0) = g 0 := by
      apply sum_congr rfl
      intro i hi
      simp [hi]
    rw [hsum,add_sub_cancel_right]
  have hf : (∑ i ∈ S, ∑ j ∈ S, F i j) =
      (∑ i ∈ S, v i*Real.cos (i*θ))^2 + (∑ i ∈ S, v i*Real.sin (i*θ))^2 := by
    rw [sq,sq,sum_mul,sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun j _ => by simp only [F,Real.cos_sub]; ring
  change 0 ≤ 2*(∑ l ∈ range (p+1), g l * Real.cos (l*θ)) - g 0
  rw [hu,hd,hf]
  positivity
