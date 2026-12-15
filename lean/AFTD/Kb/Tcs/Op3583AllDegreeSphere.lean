import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583TangentAction
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_all_degree_sphere

Topic: combinatorics   Node: 169c96cf88c1

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

At each unit vector in a real Euclidean space there is a linear functional killing functions constant on the sphere which induces an angular action along each unit axis.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_all_degree_sphere {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ = 1) :
    ∃ A : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
      ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        ∃ B : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d (inner ℝ x v) B ∧
          ∀ f, A (fun a => f (inner ℝ a v)) = B f := by
  let e := fun i : Fin d => EuclideanSpace.single i (1 : ℝ)
  let z := fun i => e i - x i • x
  have hz (i : Fin d) : ‖z i‖^2 = 1 - x i^2 := by
    simp [z,e,norm_sub_sq_real,norm_smul,hx,
      EuclideanSpace.inner_single_left,Real.norm_eq_abs]
    ring
  have hsum : ∑ i, ‖z i‖^2 = (d:ℝ)-1 := by
    simp_rw [hz]
    rw [sum_sub_distrib,← EuclideanSpace.real_norm_sq_eq,hx]
    simp
  have hproj (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 1) :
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
  have hc (i : Fin d) :
      ∃ A : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ,
        (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
        ∀ (v : EuclideanSpace ℝ (Fin d)) (f g : ℝ → ℝ) (b : ℝ),
          (∀ t, HasDerivAt f (g t) t) → HasDerivAt g b (inner ℝ x v) →
          A (fun a => f (inner ℝ a v)) =
            ‖z i‖^2*(inner ℝ x v * g (inner ℝ x v)) - (inner ℝ (z i) v)^2 * b := by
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
    obtain ⟨A,hA,hB⟩ := op3583_tangent_action hx hw ho
    refine ⟨‖z i‖^2 • A,fun f c h => by simp [hA f c h],?_⟩
    intro v f g b hf hg
    rw [LinearMap.smul_apply,smul_eq_mul,hB v f g b hf hg]
    unfold w
    rw [real_inner_smul_left]
    field_simp
  choose A hA hB using hc
  refine ⟨∑ i, A i,?_,?_⟩
  · intro f c h
    simp [LinearMap.sum_apply,fun i => hA i f c h]
  intro v hv
  let L : (ℝ → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin d) → ℝ) :=
    { toFun := fun f a => f (inner ℝ a v), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  let B := (∑ i, A i).comp L
  let t := inner ℝ x v
  have h (f g : ℝ → ℝ) (b : ℝ) (hf : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g b t) :
      B f = ((d:ℝ)-1)*(t*g t) - (1-t^2)*b := by
    change (∑ i, A i) (fun a => f (inner ℝ a v)) = _
    rw [LinearMap.sum_apply]
    simp_rw [fun i => hB i v f g b hf hg]
    rw [sum_sub_distrib,← sum_mul,← sum_mul,hsum,hproj v hv]
  refine ⟨B,⟨?_,?_,?_⟩,fun _ => rfl⟩
  · change (∑ i, A i) (fun _ => (1:ℝ)) = 0
    simp [LinearMap.sum_apply,fun i => hA i (fun _ => 1) 1 (fun _ _ => rfl)]
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*(1-s)^n * (-1)
    have h1 (s : ℝ) : HasDerivAt (fun u => (1-u)^(n+1)) (g s) s := by
      simpa [g] using (((hasDerivAt_id' s).const_sub 1).fun_pow (n+1))
    have h2 := ((((hasDerivAt_id' t).const_sub 1).fun_pow n).const_mul ((n:ℝ)+1)).mul_const (-1)
    rw [h _ g _ h1 h2]
    dsimp only [g,t]
    cases n <;> simp [pow_succ] <;> ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*s^n
    have h1 (s : ℝ) : HasDerivAt (fun u => u^(n+1)) (g s) s := by
      simpa [g] using ((hasDerivAt_id' s).fun_pow (n+1))
    have h2 := ((hasDerivAt_id' t).fun_pow n).const_mul ((n:ℝ)+1)
    rw [h _ g _ h1 h2]
    dsimp only [g,t]
    cases n <;> simp [pow_succ] <;> ring
