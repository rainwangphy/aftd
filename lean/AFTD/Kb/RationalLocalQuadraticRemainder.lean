import AFTD.Prelude

/-!
# rational_local_quadratic_remainder

Topic: analysis   Node: 11c1041ae748

Provenance: helper lemma. Critical-window campaign OP-3076

A rational function with denominator nonzero at a real point has a linear approximation there with a nonnegative quadratic error bound on a neighborhood.
-/

open Polynomial Filter Asymptotics
open scoped Topology

theorem rational_local_quadratic_remainder (p q : Polynomial ℝ) (r : ℝ) (hq : q.eval r ≠ 0) :
    ∃ D C : ℝ, 0 ≤ C ∧ ∀ᶠ x in 𝓝 r,
      |p.eval x/q.eval x - p.eval r/q.eval r - D*(x-r)| ≤ C*|x-r|^2 := by
  obtain ⟨P,hP⟩ := (Polynomial.X_sub_C_dvd_sub_C_eval (p := p) (a := r))
  obtain ⟨Q,hQ⟩ := (Polynomial.X_sub_C_dvd_sub_C_eval (p := q) (a := r))
  have ep (x : ℝ) : p.eval x - p.eval r = (x-r)*P.eval x := by
    have h := congrArg (fun z : Polynomial ℝ => z.eval x) hP
    simpa using h
  have eq (x : ℝ) : q.eval x - q.eval r = (x-r)*Q.eval x := by
    have h := congrArg (fun z : Polynomial ℝ => z.eval x) hQ
    simpa using h
  let T (x : ℝ) := (P.eval x*q.eval r-p.eval r*Q.eval x)/(q.eval x*q.eval r)
  have hT : DifferentiableAt ℝ T r := by
    dsimp [T]
    exact ((P.differentiableAt.mul_const _).sub (Q.differentiableAt.const_mul _)).div
      (q.differentiableAt.mul_const _) (mul_ne_zero hq hq)
  obtain ⟨C,hC⟩ := hT.hasDerivAt.isBigO_sub.bound
  let C' : ℝ := max C 0
  have Cpos : 0 ≤ C' := le_max_right _ _
  have hqev : ∀ᶠ x in 𝓝 r, q.eval x ≠ 0 :=
    q.continuousAt.eventually (eventually_ne_nhds hq)
  refine ⟨T r,C',Cpos,?_⟩
  filter_upwards [hC,hqev] with x hx hqx
  have identity : p.eval x/q.eval x - p.eval r/q.eval r - T r*(x-r) =
      (x-r)*(T x-T r) := by
    dsimp [T]
    have hp := ep x
    have hq' := eq x
    field_simp
    linear_combination (q.eval r)^2 * hp - (q.eval r*p.eval r)*hq' 
  rw [identity,abs_mul]
  have bound : |T x-T r| ≤ C'*|x-r| := by
    have hc : C ≤ C' := le_max_left _ _
    have hx' : |T x-T r| ≤ C*|x-r| := by simpa only [Real.norm_eq_abs] using hx
    exact hx'.trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
  calc
    |x-r| * |T x-T r| ≤ |x-r| * (C' * |x-r|) := mul_le_mul_of_nonneg_left bound (abs_nonneg _)
    _ = C' * |x-r|^2 := by ring
