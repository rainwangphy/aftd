import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarResidual

/-!
# op3583_square_inverse

Topic: combinatorics   Node: 89e48d9ea8e8

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

Every linear functional on coefficient sequences factors through the comparison operator of degree n when restricted to sequences supported strictly below n.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_square_inverse (k : ℝ) (hk : 0 < k) (n : ℕ)
    (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ) :
    ∃ ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ, ∀ v : ℕ → ℝ, (∀ i ≥ n, v i = 0) →
      ψ (op3583_square_map k n v) = φ v := by
  let S : Submodule ℝ (ℕ → ℝ) :=
    { carrier := {v | ∀ i ≥ n, v i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {_ _} h g i hi => by rw [Pi.add_apply,h i hi,g i hi,add_zero]
      smul_mem' := fun c _ h i hi => by rw [Pi.smul_apply,h i hi,smul_zero] }
  let f := (op3583_square_map k n).comp S.subtype
  have hf : LinearMap.ker f = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have h (t : ℕ) (i : ℕ) (hi : n ≤ t+i) : v.val i = 0 := by
      induction t generalizing i with
      | zero => exact v.property i (by omega)
      | succ t ih =>
        by_cases hn : n ≤ i
        · exact v.property i hn
        have hn' : (i:ℝ) < n := by exact_mod_cast Nat.lt_of_not_ge hn
        have he := congrFun hv i
        change (k+2*((i:ℝ)+1))*(n-(i:ℝ))*(k+2+i+n)*v.val i -
          2*((i:ℝ)+1)*((k+2)^2+2*(k+2)*n-(k+2)-2*((i:ℝ)+1)^2+2*(n:ℝ)^2)*v.val (i+1) -
          (k-2*((i:ℝ)+1))*((i:ℝ)+2+n)*(k-i+n)*v.val (i+2) = 0 at he
        rw [ih (i+1) (by omega),ih (i+2) (by omega),mul_zero,mul_zero,sub_zero,sub_zero] at he
        exact (mul_eq_zero.mp he).resolve_left (by positivity)
    exact Subtype.ext (funext fun i => h n i (by omega))
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective hf
  refine ⟨(φ.comp S.subtype).comp g,fun v hv => ?_⟩
  let x : S := ⟨v,hv⟩
  exact congrArg (φ.comp S.subtype) (LinearMap.congr_fun hg x)
