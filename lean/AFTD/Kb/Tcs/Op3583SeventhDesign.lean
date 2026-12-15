import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583RadialPos
import AFTD.Kb.Tcs.Op3583Radial

/-!
# op3583_seventh_design

Topic: combinatorics   Node: c27a0796be1c

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

For a common positive radial parameter the seven angular equations imply the directional moment formula for degrees one through seven in dimension eight.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_seventh_design {ι : Type} [Fintype ι]
    (v : ι → EuclideanSpace ℝ (Fin 8)) (a : ℝ) (ha : 0 < a)
    (hm : ∀ l : Fin 7, ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
      (∑ i, a^7 * op3583_radial l ((a+a⁻¹)/2) *
        op3583_angle l (inner ℝ u (v i))) = 0) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 7 → ∀ u : EuclideanSpace ℝ (Fin 8), ‖u‖ = 1 →
      (∑ i, (inner ℝ u (v i)) ^ j) =
        if Even j then (Fintype.card ι : ℝ) * ∏ l ∈ Finset.range (j/2),
          ((2*(l : ℝ)+1) / (8+2*(l : ℝ))) else 0 := by
  intro j hj hj' u hu
  let y := fun i => inner ℝ u (v i)
  have hz (l : Fin 7) : ∑ i, op3583_angle l (y i) = 0 := by
    have h := hm l u hu
    rw [← mul_sum] at h
    have ht := op3583_radial_pos l (by positivity : 0 < (a+a⁻¹)/2)
    exact (mul_eq_zero.mp h).resolve_left (by positivity)
  have h0 : ∑ i, (4*y i) = 0 := by
    trans 1 * ∑ i, op3583_angle 0 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 0 (y i) = 4*y i from rfl]
      <;> ring
    rw [hz,mul_zero]
  have h1 : ∑ i, (120*y i^2 - 15) = 0 := by
    trans 7 * ∑ i, op3583_angle 1 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 1 (y i) = 15*(8*y i^2-1)/7 from rfl]
      <;> ring
    rw [hz,mul_zero]
  have h2 : ∑ i, (260*y i^3 - 78*y i) = 0 := by
    trans 7 * ∑ i, op3583_angle 2 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 2 (y i) = 26*y i*(10*y i^2-3)/7 from rfl]
      <;> ring
    rw [hz,mul_zero]
  have h3 : ∑ i, (280*y i^4 - 140*y i^2 + 7) = 0 := by
    trans 3 * ∑ i, op3583_angle 3 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 3 (y i) = 7*(40*y i^4-20*y i^2+1)/3 from rfl]
      <;> ring
    rw [hz,mul_zero]
  have h4 : ∑ i, (8960*y i^5 - 6400*y i^3 + 800*y i) = 0 := by
    trans 63 * ∑ i, op3583_angle 4 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 4 (y i) = 160*y i*(56*y i^4-40*y i^2+5)/63 from rfl]
      <;> ring
    rw [hz,mul_zero]
  have h5 : ∑ i, (4480*y i^6 - 4200*y i^4 + 900*y i^2 - 25) = 0 := by
    trans 21 * ∑ i, op3583_angle 5 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 5 (y i) = 5*(896*y i^6-840*y i^4+180*y i^2-5)/21 from rfl]
      <;> ring
    rw [hz,mul_zero]
  have h6 : ∑ i, (1920*y i^7 - 2240*y i^5 + 700*y i^3 - 50*y i) = 0 := by
    trans 9 * ∑ i, op3583_angle 6 (y i)
    · rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [show op3583_angle 6 (y i) = 10*y i*(192*y i^6-224*y i^4+70*y i^2-5)/9 from rfl]
      <;> ring
    rw [hz,mul_zero]
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,y] at h0 h1 h2 h3 h4 h5 h6
  interval_cases j <;> norm_num [Nat.even_iff,Finset.prod_range_succ] <;>
    linarith only [h0,h1,h2,h3,h4,h5,h6]
