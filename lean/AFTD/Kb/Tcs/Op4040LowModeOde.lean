import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RadialRec
import AFTD.Kb.Tcs.Op3583RadialTerm
import AFTD.Kb.Tcs.Op3583RadialRecOde

/-!
# op4040_low_mode_ode

Topic: combinatorics   Node: 7a25a5aeaeaa

Provenance: helper lemma. OP-4040, IN-2560. Mixed radial midpoint route related to arXiv:2612.17520 and arXiv:2612.00830. For background on the continued fraction see https://www.mdpi.com/2227-7390/10/20/3903 Example 2.

For d≥2 and j≤p put P=p+(d−2)/2. The radial term G of index j evaluated at cosh x is positive continuous. On the positive ray the rescaled mode V=exp(−P log(sinh x))G(x) has nonpositive derivative and second derivative ((P−j)²+P(P+1)/sinh² x)V(x).
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace ProfileLow
open Real

lemma algebra (P j s c g q u : ℝ) (hs : 0 < s) (h : c^2=s^2+1)
    (eq : (c^2-1)*u = (2*P-1)*c*q-j*(2*P-j)*g) :
    -P*(c/s)*(s*q-P*(c/s)*g) +
      ((c*q+s*(u*s)) - P*((-(s^2)⁻¹)*g+c/s*(q*s))) =
      ((P-j)^2+P*(P+1)/s^2)*g := by
  have h' : s^2*u = (2*P-1)*c*q-j*(2*P-j)*g := by rw [h,add_sub_cancel_right] at eq; exact eq
  field_simp
  linear_combination s^2*h'+P^2*g*h

lemma neg (P j s c g q : ℝ) (hs : 0 < s) (h : c^2=s^2+1)
    (hg : 0 < g) (hq : 0 ≤ q) (hc : 0 < c) (le : c*q ≤ j*g) (hj : j ≤ P) :
    s*q - P*(c/s)*g ≤ 0 := by
  apply sub_nonpos.mpr
  field_simp
  have a := mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_right hj hg.le)) hc.le
  nlinarith only [a,hq,congrArg (fun z => z*q) h]

end ProfileLow

open Real in
theorem op4040_low_mode_ode (d : ℝ) (p j : ℕ) (hd : 2 ≤ d) (hj : j ≤ p) :
    let P := (p:ℝ)+(d-2)/2
    let G := fun x => op3583_radial_term d p j (cosh x)
    let V := fun x => exp (-P*log (sinh x)) * G x
    (∀ x : ℝ, 0 < G x) ∧ Continuous G ∧
      ∃ W : ℝ → ℝ, ∀ x : ℝ, 0 < x → W x ≤ 0 ∧ HasDerivAt V (W x) x ∧
        HasDerivAt W (((P-j)^2+P*(P+1)/(sinh x)^2)*V x) x := by
  intro P G V
  let D := fun t => exp (-P*log (sinh t))
  let U := fun t => cosh t/sinh t
  let Q := fun t => (op3583_radial_rec j (2*(p:ℝ)+d-3) t).2
  let Z := fun t => sinh t*Q (cosh t)-P*(U t*G t)
  have h : (j:ℝ) ≤ p := by exact_mod_cast hj
  have hb : 2*(j:ℝ)-1 ≤ 2*(p:ℝ)+d-3 := by linarith
  have info (x : ℝ) := op3583_radial_rec_ode j _ hb _ (one_le_cosh x)
  have dg (x : ℝ) : HasDerivAt G (Q (cosh x)*sinh x) x :=
    (info x).2.2.2.1.comp x (hasDerivAt_cosh x)
  refine ⟨fun x => (info x).1,continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt,
    fun x => D x*Z x, fun x hx => ?_⟩
  have hs := sinh_pos_iff.mpr hx
  have hc := cosh_pos x
  have dD : HasDerivAt D (D x*(-P*U x)) x :=
    (((hasDerivAt_sinh x).log hs.ne').const_mul (-P)).exp
  have du : HasDerivAt U (-((sinh x)^2)⁻¹) x := by
    convert! (hasDerivAt_cosh x).div (hasDerivAt_sinh x) hs.ne' using 1
    field_simp
    linarith [sinh_sq x]
  obtain ⟨pg,nq,le,_,u,dq,eq⟩ := info x
  have dQ : HasDerivAt (fun t => Q (cosh t)) (u*sinh x) x :=
    dq.comp x (hasDerivAt_cosh x)
  refine ⟨mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_,?_,?_⟩
  · have a := ProfileLow.neg P j _ _ _ _ hs (cosh_sq x) pg nq hc le (by unfold P; linarith)
    unfold Z U
    rw [←mul_assoc P]
    exact a
  · convert! dD.mul (dg x) using 1
    unfold Z
    ring
  · have dZ := ((hasDerivAt_sinh x).mul dQ).sub ((du.mul (dg x)).const_mul P)
    have e : (cosh x^2-1)*u = (2*P-1)*cosh x*Q (cosh x) - (j:ℝ)*(2*P-j)*G x := by
      rw [show 2*P-1=2*(p:ℝ)+d-3 by unfold P; ring,
        show 2*P-j=2*(p:ℝ)+d-3+1-j by unfold P; ring]
      exact eq
    have a := ProfileLow.algebra P j _ _ _ _ _ hs (cosh_sq x) e
    convert! dD.mul dZ using 1
    try simp only [Pi.mul_apply,Pi.sub_apply]
    change _ * (D x*G x) = D x * (-P*U x)*Z x + _
    unfold Z U
    linear_combination -D x*a
