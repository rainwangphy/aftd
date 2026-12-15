import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle
import AFTD.Kb.Tcs.Op3583CircleRotation

/-!
# op3583_spherical_operator

Topic: combinatorics   Node: e0761e14a525

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

At each unit vector x in real Euclidean eight-space there is a linear functional that kills functions constant on the sphere and acts on the seven zonal polynomials with any unit axis as evaluation at x multiplied by k(k+6) in degree k.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_spherical_operator (x : EuclideanSpace ℝ (Fin 8)) (hx : ‖x‖ = 1) :
    ∃ A : (EuclideanSpace ℝ (Fin 8) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : EuclideanSpace ℝ (Fin 8) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
      ∀ (v : EuclideanSpace ℝ (Fin 8)), ‖v‖ = 1 → ∀ (l : Fin 7),
        A (fun a => op3583_angle l (inner ℝ a v)) =
          ((l.val : ℝ)+1)*((l.val : ℝ)+7)*op3583_angle l (inner ℝ x v) := by
  let e := fun i : Fin 8 => EuclideanSpace.single i (1 : ℝ)
  let z := fun i => e i - x i • x
  let q := fun y : ℝ => (![0,-240/49,-1560*y/49,-40*(12*y^2-1)/3,
    -12800*y*(14*y^2-3)/441,-200*(224*y^4-84*y^2+3)/49,
    -40*y*(288*y^4-160*y^2+15)/9] : Fin 7 → ℝ)
  have hz (i : Fin 8) : ‖z i‖^2 = 1 - x i^2 := by
    simp [z,e,norm_sub_sq_real,norm_smul,hx,
      EuclideanSpace.inner_single_left,Real.norm_eq_abs]
    ring
  have hsum : ∑ i, ‖z i‖^2 = 7 := by
    simp_rw [hz]
    rw [sum_sub_distrib,← EuclideanSpace.real_norm_sq_eq,hx]
    norm_num
  have hproj (v : EuclideanSpace ℝ (Fin 8)) (hv : ‖v‖ = 1) :
      ∑ i, (inner ℝ (z i) v)^2 = 1-(inner ℝ x v)^2 := by
    have he : ∑ i, x i * v i = inner ℝ x v := by
      rw [PiLp.inner_apply]
      simp [RCLike.inner_apply,mul_comm]
    trans ∑ i, (v i^2 - (2 * inner ℝ x v) * (x i * v i) + (inner ℝ x v)^2 * x i^2)
    · apply sum_congr rfl
      intro i _
      simp [z,e,inner_sub_left,real_inner_smul_left,EuclideanSpace.inner_single_left]
      ring
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,he,
      ← EuclideanSpace.real_norm_sq_eq,← EuclideanSpace.real_norm_sq_eq,hx,hv]
    ring
  have hc (i : Fin 8) :
      ∃ A : (EuclideanSpace ℝ (Fin 8) → ℝ) →ₗ[ℝ] ℝ,
        (∀ f : EuclideanSpace ℝ (Fin 8) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
        ∀ (v : EuclideanSpace ℝ (Fin 8)) (l : Fin 7),
          let y := inner ℝ x v
          A (fun a => op3583_angle l (inner ℝ a v)) =
            ‖z i‖^2*(((l.val : ℝ)+1)*((l.val : ℝ)+7)*op3583_angle l y/7) +
            (7*(inner ℝ (z i) v)^2-‖z i‖^2*(1-y^2))*q y l := by
    by_cases hi : z i = 0
    · exact ⟨0,by simp,by simp [hi]⟩
    have hi' := norm_pos_iff.mpr hi
    let w := ‖z i‖⁻¹ • z i
    have hw : ‖w‖ = 1 := by
      rw [show w = ‖z i‖⁻¹ • z i from rfl,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_cancel₀ hi'.ne']
    have ho : inner ℝ x w = 0 := by
      simp [w,z,e,real_inner_smul_right,inner_sub_right,
        hx,EuclideanSpace.inner_single_right]
    obtain ⟨A,hA,hB⟩ := op3583_circle_rotation x w hx hw ho
    refine ⟨‖z i‖^2 • A,fun f c h => by simp [hA f c h],?_⟩
    intro v l
    rw [LinearMap.smul_apply,smul_eq_mul,hB]
    change ‖z i‖^2 * (_ + (7*(inner ℝ w v)^2 - _)*q (inner ℝ x v) l) = _
    unfold w
    rw [real_inner_smul_left]
    field_simp
  choose A hA hB using hc
  refine ⟨∑ i, A i,?_,?_⟩
  · intro f c h
    simp [LinearMap.sum_apply,fun i => hA i f c h]
  · intro v hv l
    rw [LinearMap.sum_apply]
    simp_rw [hB]
    rw [sum_add_distrib,← sum_mul,← sum_mul,sum_sub_distrib,← mul_sum,← sum_mul,
      hsum,hproj v hv]
    ring
