import AFTD.Prelude

/-!
# op4040_high_mode_ode

Topic: combinatorics   Node: 4b2222e9aa14

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

For P,b positive take 0≤R≤1 solving x(1+x)R′ = P+b−(P+(P+1/2)x)R−b(1+x)R² and L′=bR/x. The function V(t)=exp(−P log(sinh t)+L(1/sinh² t)) on the positive ray has nonpositive derivative and second derivative ((P+2b)²+P(P+1)/sinh² t)V(t).
-/

set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
namespace ProfileHigh
open Real

lemma identity (P b h r u : ℝ) (hu : u^2 = 1+h) (hh : 0 < h) :
    4*b*h*(P+b-(P+(P+1/2)*h)*r-b*(1+h)*r^2)/(h*(1+h))*u^2 +
      (P+2*b*r)*h + (P+2*b*r)^2*u^2 = (P+2*b)^2+P*(P+1)*h := by
  rw [hu]
  field_simp
  ring

lemma ds (x : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t => ((sinh t)^2)⁻¹) (-2*((sinh x)^2)⁻¹*(cosh x/sinh x)) x ∧
    HasDerivAt (fun t => cosh t/sinh t) (-((sinh x)^2)⁻¹) x ∧
    (cosh x/sinh x)^2 = 1+((sinh x)^2)⁻¹ := by
  have hs := sinh_pos_iff.mpr hx
  refine ⟨?_,?_,?_⟩
  · convert! ((hasDerivAt_sinh x).pow 2).inv (by simp only [Pi.pow_apply]; positivity) using 1
    simp only [Pi.pow_apply]
    norm_num
    field_simp

  · convert! (hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs.ne' using 1
    field_simp
    linarith [sinh_sq x]
  · field_simp
    linarith [sinh_sq x]

end ProfileHigh

open Real ProfileHigh in
theorem op4040_high_mode_ode (P b : ℝ) (hp : 0 < P) (hb : 0 < b)
    (R L : ℝ → ℝ) (h : ∀ x : ℝ, 0 < x →
      0 ≤ R x ∧ R x ≤ 1 ∧
      HasDerivAt R ((P+b-(P+(P+1/2)*x)*R x-b*(1+x)*(R x)^2)/(x*(1+x))) x ∧
      HasDerivAt L (b*(R x/x)) x) :
    let V := fun x => exp (-P*log (sinh x)) * exp (L (((sinh x)^2)⁻¹))
    ∃ W : ℝ → ℝ, ∀ x : ℝ, 0 < x → W x ≤ 0 ∧ HasDerivAt V (W x) x ∧
      HasDerivAt W (((P+2*b)^2+P*(P+1)/(sinh x)^2)*V x) x := by
  intro V
  let H := fun x => ((sinh x)^2)⁻¹
  let U := fun x => cosh x/sinh x
  let S := fun x => P+2*b*R (H x)
  let Y := fun x => -S x*U x
  refine ⟨fun x => Y x*V x,fun x hx => ?_⟩
  have hs := sinh_pos_iff.mpr hx
  have ph : 0 < H x := by unfold H; positivity
  have pu : 0 < U x := div_pos (cosh_pos x) hs
  obtain ⟨dh,du,eu⟩ := ds x hx
  change HasDerivAt H (-2*H x*U x) x at dh
  change HasDerivAt U (-H x) x at du
  obtain ⟨hr,_,dr,dl⟩ := h _ ph
  have dv : HasDerivAt V (Y x*V x) x := by
    convert! (((((hasDerivAt_sinh x).log hs.ne').const_mul (-P)).exp).mul
      ((dl.comp x dh).exp)) using 1
    simp only [Function.comp_apply]
    change Y x*V x = exp (-P*log (sinh x)) * (-P*U x) * exp (L (H x)) +
      exp (-P*log (sinh x)) * (exp (L (H x)) * (b*(R (H x)/H x)*(-2*H x*U x)))
    change Y x*(exp (-P*log (sinh x))*exp (L (H x))) = _
    unfold Y S
    field_simp
    ring
  have dy : HasDerivAt Y (((P+2*b)^2+P*(P+1)/(sinh x)^2)-(Y x)^2) x := by
    convert! ((((dr.comp x dh).const_mul (2*b)).const_add P).neg.mul du) using 1
    have e := identity P b (H x) (R (H x)) (U x) eu ph
    simp only [Function.comp_apply,Pi.neg_apply]
    rw [div_eq_mul_inv (P*(P+1))]
    change ((P+2*b)^2+P*(P+1)*H x)-(Y x)^2 = _
    unfold Y S
    linear_combination -e
  refine ⟨mul_nonpos_of_nonpos_of_nonneg ?_ (by unfold V; positivity),dv,?_⟩
  · have ps : 0 ≤ S x := by unfold S; positivity
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ps) pu.le
  convert! dy.mul dv using 1
  ring
