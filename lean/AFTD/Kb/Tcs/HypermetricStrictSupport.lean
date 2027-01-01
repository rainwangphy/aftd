import AFTD.Prelude

/-!
# hypermetric_strict_support

Topic: combinatorics   Node: ea6bfee324dd

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Step in the two-location reduction of hypermetric_stationary_coordinates.

Let A be real symmetric on a finite set, strictly negative on nonzero zero-sum vectors. Suppose u and v vanish outside S, with Au equal to a and Av equal to b on S, where b>0. Then av=bu.
-/

open Finset in
theorem hypermetric_strict_support {I : Type*} [Fintype I]
    (A : I → I → ℝ)
    (asym : ∀ i k, A i k = A k i)
    (neg : ∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * A i k) < 0)
    (S : I → Prop) (u v : I → ℝ) (a b : ℝ) (hb : 0 < b)
    (us : ∀ i, ¬ S i → u i = 0) (vs : ∀ i, ¬ S i → v i = 0)
    (au : ∀ i, S i → ∑ k, A i k * u k = a)
    (av : ∀ i, S i → ∑ k, A i k * v k = b) :
    ∀ i, a * v i = b * u i := by
  let h (i : I) := a * v i - b * u i
  have h0 (i) (e : ¬ S i) : h i = 0 := by simp [h,us i e,vs i e]
  have ah (i) (e : S i) : ∑ k, A i k * h k = 0 := by
    calc
      _ = a * (∑ k, A i k * v k) - b * (∑ k, A i k * u k) := by
        rw [mul_sum,mul_sum,← sum_sub_distrib]
        exact sum_congr rfl fun k _ => by unfold h; ring
      _ = 0 := by rw [av i e,au i e]; ring
  have tot : ∑ i, h i = 0 := by
    suffices hsum : (∑ i, h i) * b = 0 from (mul_eq_zero.mp hsum).resolve_right hb.ne'
    calc
      _ = ∑ i, ∑ k, h i * (A i k * v k) := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
        by_cases e : S i
        · rw [av i e]
        · rw [h0 i e,zero_mul,zero_mul]
      _ = ∑ k, v k * (∑ i, A k i * h i) := by
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [asym i k]; ring
      _ = 0 := by
        refine sum_eq_zero fun k _ => ?_
        by_cases e : S k
        · rw [ah k e,mul_zero]
        · rw [vs k e,zero_mul]
  have quad : (∑ i, ∑ k, h i * h k * A i k) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases e : S i
    · calc
        _ = h i * (∑ k, A i k * h k) := by
          rw [mul_sum]
          exact sum_congr rfl fun k _ => by ring
        _ = 0 := by rw [ah i e,mul_zero]
    · simp [h0 i e]
  have hz : h = 0 := by
    by_contra z
    exact (neg h z tot).ne quad
  exact fun i => sub_eq_zero.mp (congrFun hz i)
