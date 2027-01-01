import AFTD.Prelude
import AFTD.Kb.Tcs.HypermetricStrictSupport

/-!
# hypermetric_rank_one_residual

Topic: combinatorics   Node: 08b663e2b43b

Provenance: helper lemma. OP-4383, arXiv:2612.38194 §4. Step in the two-location reduction of hypermetric_stationary_coordinates.

Let A be hollow symmetric with positive off-diagonals and strictly negative on nonzero zero-sum vectors. Suppose p has sum one and Ap=1. If 0<c<1, d>0, pᵢ=(1−c)(1−xᵢ) and Aᵢₖ(c+d xᵢxₖ)=1 off diagonal, then p and x are entrywise nonnegative.
-/

open Finset in
theorem hypermetric_rank_one_residual {I : Type*} [Fintype I]
    (A : I → I → ℝ) (p x : I → ℝ) (c d : ℝ)
    (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d)
    (ha : ∀ i k, i ≠ k → 0 < A i k) (aa : ∀ i, A i i = 0)
    (asym : ∀ i k, A i k = A k i)
    (neg : ∀ h : I → ℝ, h ≠ 0 → (∑ i, h i) = 0 →
      (∑ i, ∑ k, h i * h k * A i k) < 0)
    (mass : ∑ i, p i = 1)
    (mix : ∀ i, ∑ k, A i k * p k = 1)
    (row : ∀ i, p i = (1-c) * (1-x i))
    (recip : ∀ i k, i ≠ k → A i k * (c + d*x i*x k) = 1) :
    ∀ i, 0 ≤ p i ∧ 0 ≤ x i := by
  classical
  have hr : 0 < 1-c := sub_pos.mpr hc1
  let u (i : I) := if x i = 0 then (0:ℝ) else p i
  let v (i : I) := d * p i * x i
  let a := 1 - ∑ k, (p k - u k) / c
  have us (i) (e : ¬ x i ≠ 0) : u i = 0 := if_pos (not_ne_iff.mp e)
  have vs (i) (e : ¬ x i ≠ 0) : v i = 0 := by simp [v,not_ne_iff.mp e]
  have au (i) (hi : x i ≠ 0) : ∑ k, A i k * u k = a := by
    unfold a
    rw [← mix i,← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : x k = 0
    · have h := recip i k (fun e => hi (e.symm ▸ hk))
      rw [hk,mul_zero,add_zero] at h
      rw [show u k = 0 from if_pos hk]
      rw [mul_zero,sub_zero,eq_comm,sub_eq_zero,eq_div_iff hc.ne']
      linear_combination p k * h
    · simp [u,hk]
  have av (i) (hi : x i ≠ 0) : ∑ k, A i k * v k = 1-c := by
    have step : c + x i * (∑ k, A i k * v k) = 1 - p i := by
      calc
        _ = ∑ k, (c * (A i k * p k) + x i * (A i k * v k)) := by
          rw [sum_add_distrib,← mul_sum,← mul_sum,mix i,mul_one]
        _ = ∑ k, (p k - if i=k then p k else 0) := by
          refine sum_congr rfl fun k _ => ?_
          by_cases h : i=k
          · subst k; simp [aa]
          rw [if_neg h,sub_zero]
          unfold v
          linear_combination p k * (recip i k h)
        _ = 1 - p i := by rw [sum_sub_distrib,mass]; simp
    apply mul_left_cancel₀ hi
    linarith only [step,row i]
  have fixed := hypermetric_strict_support A asym neg (fun i => x i ≠ 0)
    u v a (1-c) hr us vs au av
  have val (i) (hi : x i ≠ 0) (hp : p i ≠ 0) : a * d * x i = 1-c := by
    have z := fixed i
    rw [show u i = p i from if_neg hi] at z
    apply mul_right_cancel₀ hp
    unfold v at z
    linear_combination z
  have nn (i k) : 0 ≤ A i k := by
    by_cases h : i=k
    · subst k; exact (aa i).ge
    · exact (ha i k h).le
  intro i
  constructor
  · by_contra! pi
    have xi : 1 < x i := by
      by_contra! h
      apply pi.not_ge
      rw [row i]
      exact mul_nonneg hr.le (sub_nonneg.mpr h)
    have xi0 : 0 < x i := zero_lt_one.trans xi
    have eq := val i xi0.ne' pi.ne
    have ad : 0 < a*d := pos_of_mul_pos_left (hr.trans_eq eq.symm) xi0.le
    have apos := pos_of_mul_pos_left ad hd.le
    have small (k) : u k ≤ 0 := by
      by_contra! h
      by_cases z : x k = 0
      · simp [u,z] at h
      have pk : 0 < p k := by simpa [u,z] using h
      have same := mul_left_cancel₀ ad.ne' ((val k z pk.ne').trans eq.symm)
      rw [row k,same] at pk
      exact pk.not_ge (mul_nonpos_of_nonneg_of_nonpos hr.le (sub_nonpos.mpr xi.le))
    have low : a ≤ 0 := by
      rw [← au i xi0.ne']
      exact sum_nonpos fun k _ => mul_nonpos_of_nonneg_of_nonpos (nn i k) (small k)
    exact apos.not_ge low
  · by_contra! xi
    have pi : 0 < p i := by rw [row]; exact mul_pos hr (by linarith)
    have eq := val i xi.ne pi.ne'
    have ad : a*d < 0 := by
      by_contra! h
      apply hr.not_ge
      rw [← eq]
      exact mul_nonpos_of_nonneg_of_nonpos h xi.le
    have large (k) : 0 ≤ u k := by
      by_contra! h
      by_cases z : x k = 0
      · simp [u,z] at h
      have pk : p k < 0 := by simpa [u,z] using h
      have same := mul_left_cancel₀ ad.ne ((val k z pk.ne).trans eq.symm)
      rw [row k,same] at pk
      exact pk.not_ge (mul_nonneg hr.le (by linarith))
    have high : 0 ≤ a := by
      rw [← au i xi.ne]
      exact sum_nonneg fun k _ => mul_nonneg (nn i k) (large k)
    exact ad.not_ge (mul_nonneg high hd.le)
