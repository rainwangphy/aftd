import AFTD.Prelude

/-!
# op3583_quartic_homogeneous

Topic: combinatorics   Node: 9c8c449b496c

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

If the sum of (z_i − t times the projection onto v_i) to the fourth power is constant on the unit sphere, with t positive and N positive, there is a real k making both displayed homogeneous sums vanish for every vector.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_homogeneous {d N : ℕ} (v : Fin N → EuclideanSpace ℝ (Fin d))
    (z : Fin N → ℝ) (t : ℝ) (ht : 0 < t)
    (hc : ∃ K : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      (∑ i, (z i - t * inner ℝ x (v i))^4) = K) (hN : 0 < N) :
    ∃ k : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      (∑ i, (z i^3 * inner ℝ x (v i) * ‖x‖^2 +
        t^2*z i*(inner ℝ x (v i))^3)) = 0 ∧
      (∑ i, (6*z i^2*(inner ℝ x (v i))^2 * ‖x‖^2 +
        t^2*(inner ℝ x (v i))^4 - k*‖x‖^4)) = 0 := by
  obtain ⟨K,hK⟩ := hc
  let k := (K-∑ i, z i^4) / ((N : ℝ)*t^2)
  refine ⟨k, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp : ∀ s : ℝ, |s| = 1 →
      (∑ i, (‖x‖ * z i - s*t * inner ℝ x (v i))^4) = ‖x‖^4*K := by
    intro s hs
    have hx' : ‖(s / ‖x‖) • x‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_div,hs,abs_of_pos hn,div_mul_cancel₀ _ hn.ne']
    rw [← hK _ hx',mul_sum]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left, ← mul_pow]
    congr 1
    field_simp
  have h1 := hp 1 (by simp)
  have h2 := hp (-1) (by simp)
  constructor
  · apply mul_left_cancel₀ (by positivity : 8 * ‖x‖ * t ≠ 0)
    rw [mul_zero,← sub_self (‖x‖^4*K),← h2]
    conv_rhs => rhs; rw [h2,← h1]
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  · have hk : (N : ℝ) * t^2*k = K-∑ i, z i^4 :=
      mul_div_cancel₀ _ (by positivity)
    apply mul_left_cancel₀ (by positivity : 2*t^2 ≠ 0)
    rw [mul_zero]
    calc
      _ = ∑ i, ((‖x‖ * z i - 1*t * inner ℝ x (v i))^4 +
          (‖x‖ * z i - (-1)*t * inner ℝ x (v i))^4 -
          2*‖x‖^4 * z i^4 - 2*‖x‖^4*t^2*k) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      _ = 0 := by
        rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,h1,h2,← mul_sum,sum_const,
          card_univ,Fintype.card_fin,nsmul_eq_mul]
        linear_combination -2*‖x‖^4 * hk
