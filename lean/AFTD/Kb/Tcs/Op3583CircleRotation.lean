import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Angle

/-!
# op3583_circle_rotation

Topic: combinatorics   Node: 52e080ed6798

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 with d = 8 and p = 7, using the paired identity and the angular polynomial from Section 4.4.

Given an orthonormal pair x,w in real Euclidean eight-space there is a real linear functional on functions of the vector argument that kills functions constant on the unit sphere and acts on each zonal polynomial as displayed, with an explicit quadratic correction in the w projection.
-/

open Finset
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

theorem op3583_circle_rotation (x w : EuclideanSpace ℝ (Fin 8)) (hx : ‖x‖ = 1)
    (hw : ‖w‖ = 1) (ho : inner ℝ x w = 0) :
    ∃ A : (EuclideanSpace ℝ (Fin 8) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : EuclideanSpace ℝ (Fin 8) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
      ∀ (v : EuclideanSpace ℝ (Fin 8)) (l : Fin 7),
        let y := inner ℝ x v
        let q : Fin 7 → ℝ := ![0,-240/49,-1560*y/49,-40*(12*y^2-1)/3,
          -12800*y*(14*y^2-3)/441,-200*(224*y^4-84*y^2+3)/49,
          -40*y*(288*y^4-160*y^2+15)/9]
        A (fun a => op3583_angle l (inner ℝ a v)) =
          ((l.val : ℝ)+1)*((l.val : ℝ)+7)*op3583_angle l y/7 +
          (7*(inner ℝ w v)^2-(1-y^2))*q l := by
  let c : Fin 8 → ℝ := ![1,-1,0,3/5,-3/5,4/5,-4/5,5/13]
  let s : Fin 8 → ℝ := ![0,0,1,4/5,4/5,3/5,3/5,12/13]
  let b : Fin 8 → ℝ := ![425/36,-2/9,16/5,1250/49,-625/448,-5000/189,5000/4851,
    -62748517/4656960]
  have hb : ∑ i, b i = 0 := by norm_num [b,Fin.sum_univ_succ]
  have hcs (i : Fin 8) : (c i)^2 + (s i)^2 = 1 := by fin_cases i <;> norm_num [c,s]
  let A : (EuclideanSpace ℝ (Fin 8) → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, (b i/2) • (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (c i • x + s i • w) +
      LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (c i • x - s i • w))
  refine ⟨A,?_,?_⟩
  · intro f k hk
    have h1 (i : Fin 8) : ‖c i • x + s i • w‖ = 1 := by
      have he := norm_add_sq_real (c i • x) (s i • w)
      rw [real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,
        hx,hw,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at he
      nlinarith [hcs i,norm_nonneg (c i • x + s i • w)]
    have h2 (i : Fin 8) : ‖c i • x - s i • w‖ = 1 := by
      have he := norm_sub_sq_real (c i • x) (s i • w)
      rw [real_inner_smul_left,real_inner_smul_right,ho,norm_smul,norm_smul,
        hx,hw,mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs] at he
      nlinarith [hcs i,norm_nonneg (c i • x - s i • w)]
    simp only [A,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.proj_apply,smul_eq_mul]
    calc
      _ = ∑ i, b i*k := by
        apply sum_congr rfl
        intro i _
        rw [hk _ (h1 i),hk _ (h2 i)]
        ring
      _ = 0 := by rw [← sum_mul,hb,zero_mul]
  · intro v l
    simp only [A,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.proj_apply,smul_eq_mul,inner_add_left,inner_sub_left,real_inner_smul_left]
    fin_cases l <;> norm_num [Fin.sum_univ_succ,b,c,s,op3583_angle] <;> ring
