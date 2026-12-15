import AFTD.Prelude

/-!
# op3583_quartic_trace

Topic: combinatorics   Node: b5a4ee173ef2

Provenance: helper lemma. Helper for the eighth-power case of OP-3583, arXiv:2612.17520, Conjecture 4.3.

For the indicated cubic and quartic in a real Euclidean vector, the sums of their centered second differences in the unit coordinate directions have the displayed values, after subtracting the pure coordinate terms for the quartic.
-/

open Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

theorem op3583_quartic_trace {d : ℕ} (z w k : ℝ)
    (v x : EuclideanSpace ℝ (Fin d)) :
    let U := fun a : EuclideanSpace ℝ (Fin d) =>
      z^3 * inner ℝ a v * ‖a‖^2 + w*z*(inner ℝ a v)^3
    let V := fun a : EuclideanSpace ℝ (Fin d) =>
      6*z^2*(inner ℝ a v)^2 * ‖a‖^2 + w*(inner ℝ a v)^4 - k*‖a‖^4
    let e := fun j : Fin d => EuclideanSpace.single j (1 : ℝ)
    (∑ j, (U (x+e j) + U (x-e j) - 2*U x)) =
      2 * (((d : ℝ)+2)*z^2 + 3*w*‖v‖^2)*z*inner ℝ x v ∧
    (∑ j, (V (x+e j) + V (x-e j) - 2*V x - 2*V (e j))) =
      12*(((d : ℝ)+4)*z^2 + w*‖v‖^2)*(inner ℝ x v)^2 +
      (12*z^2*‖v‖^2-4*((d : ℝ)+2)*k)*‖x‖^2 := by
  intro U V e
  have hxy : ∑ j, x j * v j = inner ℝ x v := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply, mul_comm]
  have hx := EuclideanSpace.real_norm_sq_eq x
  have hv := EuclideanSpace.real_norm_sq_eq v
  constructor
  · trans ∑ j, (2*z^3*inner ℝ x v + 4*z^3*(x j * v j) +
      6*w*z*inner ℝ x v * (v j)^2)
    · apply sum_congr rfl
      intro j _
      simp [U,e,inner_add_left,inner_sub_left,norm_add_sq_real,norm_sub_sq_real,
        EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right]
      ring
    rw [sum_add_distrib,sum_add_distrib,sum_const,← mul_sum,← mul_sum,hxy,← hv]
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  · trans ∑ j, (12*z^2*(inner ℝ x v)^2 + 48*z^2*inner ℝ x v*(x j * v j) +
      (12*z^2*‖x‖^2 + 12*w*(inner ℝ x v)^2)*(v j)^2 -
      4*k*‖x‖^2 - 8*k*(x j)^2)
    · apply sum_congr rfl
      intro j _
      simp only [V,e,inner_add_left,inner_sub_left,show 4 = 2*2 from rfl, pow_mul,
        norm_add_sq_real,norm_sub_sq_real,EuclideanSpace.inner_single_left,
        EuclideanSpace.inner_single_right,PiLp.norm_single,starRingEnd_apply,
        star_trivial,one_mul,norm_one]
      ring
    rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_add_distrib,
      sum_const,sum_const,← mul_sum,← mul_sum,← mul_sum,hxy,← hv,← hx]
    simp only [card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
