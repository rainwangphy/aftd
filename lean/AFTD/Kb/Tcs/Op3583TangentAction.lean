import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583LinearDerivative

/-!
# op3583_tangent_action

Topic: combinatorics   Node: f210af5572ff

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

At a unit vector x with an orthogonal unit tangent w there is a linear functional vanishing on functions constant on the sphere. On a twice differentiable zonal function of inner product z with an axis v it returns z times the first derivative minus the squared inner product with w times the second derivative.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_tangent_action {d : ℕ} {x w : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) (ho : inner ℝ x w = 0) :
    ∃ A : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] ℝ,
      (∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ∀ c : ℝ, (∀ a, ‖a‖ = 1 → f a = c) → A f = 0) ∧
      ∀ (v : EuclideanSpace ℝ (Fin d)) (f g : ℝ → ℝ) (b : ℝ),
        (∀ t, HasDerivAt f (g t) t) → HasDerivAt g b (inner ℝ x v) →
        A (fun a => f (inner ℝ a v)) =
          inner ℝ x v * g (inner ℝ x v) - (inner ℝ w v)^2 * b := by
  obtain ⟨D,hD⟩ := op3583_linear_derivative
  let C (t : ℝ) := Real.cos t • x + Real.sin t • w
  have hc (t : ℝ) : ‖C t‖ = 1 := by
    have hsq : ‖C t‖^2 = 1 := by
      unfold C
      rw [norm_add_sq_real,norm_smul,norm_smul,hx,hw,
        real_inner_smul_left,real_inner_smul_right,ho,Real.norm_eq_abs,Real.norm_eq_abs]
      nlinarith [Real.sin_sq_add_cos_sq t, sq_abs (Real.sin t), sq_abs (Real.cos t)]
    nlinarith [norm_nonneg (C t)]
  let L : (EuclideanSpace ℝ (Fin d) → ℝ) →ₗ[ℝ] (ℝ → ℝ) :=
    { toFun := fun f t => f (C t), map_add' := by intros; rfl, map_smul' := by intros; rfl }
  refine ⟨-((LinearMap.proj (R := ℝ) 0).comp (D.comp (D.comp L))),?_,?_⟩
  · intro f c h
    have hf : L f = fun _ => c := funext (fun t => h _ (hc t))
    have hz : D (fun _ => c) = fun _ => 0 := funext (fun t => hD _ _ _ (hasDerivAt_const t c))
    change -(D (D (L f)) 0) = 0
    rw [hf,hz,hD _ _ _ (hasDerivAt_const (0:ℝ) (0:ℝ)),neg_zero]
  intro v f g b hf hg
  let z := inner ℝ x v
  let y := inner ℝ w v
  let F := fun t => Real.cos t * z + Real.sin t * y
  let G := fun t => -Real.sin t * z + Real.cos t * y
  have hF (t : ℝ) : HasDerivAt F (G t) t :=
    ((Real.hasDerivAt_cos t).mul_const z).add ((Real.hasDerivAt_sin t).mul_const y)
  have hG : HasDerivAt G (-z) 0 := by
    convert! (((Real.hasDerivAt_sin 0).neg.mul_const z).add
      ((Real.hasDerivAt_cos 0).mul_const y)) using 1
    simp
  have he : L (fun a => f (inner ℝ a v)) = f ∘ F := by
    ext t
    change f (inner ℝ (C t) v) = _
    simp [C,inner_add_left,real_inner_smul_left,F,z,y]
  have h1 : D (f ∘ F) = fun t => g (F t) * G t :=
    funext (fun t => hD _ t _ ((hf (F t)).comp t (hF t)))
  have hz : F 0 = z := by simp [F]
  have hy : G 0 = y := by simp [G]
  have h2 : HasDerivAt (fun t => g (F t) * G t) (b * G 0 * G 0 + g (F 0) * -z) 0 :=
    (hg.comp_of_eq 0 (hF 0) hz.symm).mul hG
  change -(D (D (L (fun a => f (inner ℝ a v)))) 0) = z * g z - y^2 * b
  rw [he,h1,hD _ _ _ h2,hz,hy]
  ring
