import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583LinearDerivative
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_angular_action_exists

Topic: combinatorics   Node: b80205ca07c8

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

For each d and z there exists an angular action.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

theorem op3583_angular_action_exists (d t : ℝ) :
    ∃ B : (ℝ → ℝ) →ₗ[ℝ] ℝ, op3583_angular_action d t B := by
  obtain ⟨D,hD⟩ := op3583_linear_derivative
  let B : (ℝ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (d-1)*(t*D f t) - (1-t^2)*D (D f) t
      map_add' := by intros; simp only [map_add,Pi.add_apply]; ring
      map_smul' := by intros; simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have h (f g : ℝ → ℝ) (b : ℝ) (hf : ∀ s, HasDerivAt f (g s) s) (hg : HasDerivAt g b t) :
      B f = (d-1)*(t*g t) - (1-t^2)*b := by
    have he : D f = g := funext fun s => hD _ _ _ (hf s)
    change (d-1)*(t*D f t) - (1-t^2)*D (D f) t = _
    rw [he,hD _ _ _ hg]
  refine ⟨B,?_,?_,?_⟩
  · rw [h _ (fun _ => 0) 0 (fun s => hasDerivAt_const s _) (hasDerivAt_const t _)]
    ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*(1-s)^n * (-1)
    have h1 (s : ℝ) : HasDerivAt (fun u => (1-u)^(n+1)) (g s) s := by
      simpa [g] using (((hasDerivAt_id' s).const_sub 1).fun_pow (n+1))
    have h2 := ((((hasDerivAt_id' t).const_sub 1).fun_pow n).const_mul ((n:ℝ)+1)).mul_const (-1)
    rw [h _ g _ h1 h2]
    dsimp only [g]
    cases n <;> simp [pow_succ] <;> ring
  · intro n
    let g := fun s : ℝ => ((n:ℝ)+1)*s^n
    have h1 (s : ℝ) : HasDerivAt (fun u => u^(n+1)) (g s) s := by
      simpa [g] using ((hasDerivAt_id' s).fun_pow (n+1))
    have h2 := ((hasDerivAt_id' t).fun_pow n).const_mul ((n:ℝ)+1)
    rw [h _ g _ h1 h2]
    dsimp only [g]
    cases n <;> simp [pow_succ] <;> ring
