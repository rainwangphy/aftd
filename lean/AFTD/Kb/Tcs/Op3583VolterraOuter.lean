import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583VolterraRadial
import AFTD.Kb.Tcs.Op3583OuterComparison

/-!
# op3583_volterra_outer

Topic: combinatorics   Node: 1ca879b2a6e3

Provenance: helper lemma. OP-3583, arXiv:2612.17520, Conjecture 4.3. New comparison via radial transport and cancellation over all radii.

In the coordinate u=p log((r+1/r)/2) the product of the weights r^p and s^p times cosh of the coordinate difference is strictly below the mean of the squared weights for distinct radii.
-/

open Polynomial Finset in
theorem op3583_volterra_outer (p : ℕ) (hp : 0 < p) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    (r^p)*(s^p)*PowerSweep.base (p*Real.log ((r+r⁻¹)/2)) (p*Real.log ((s+s⁻¹)/2)) <
      ((r^p)^2+(s^p)^2)/2 := by
  have h (t : ℝ) (ht : 1 ≤ t) :
      0 < t^p ∧ 0 ≤ (p:ℝ)*t^(p-1) ∧ t*((p:ℝ)*t^(p-1)) ≤ (p:ℝ)*t^p ∧
      HasDerivAt (fun y => y^p) ((p:ℝ)*t^(p-1)) t := by
    have pt : 0<t := by linarith
    refine ⟨by positivity,by positivity,?_,hasDerivAt_pow p t⟩
    rw [mul_left_comm,←pow_succ',Nat.sub_add_cancel hp]
  let X := (r+r⁻¹)/2
  let Y := (s+s⁻¹)/2
  have px : 0<X := by unfold X; positivity
  have py : 0<Y := by unfold Y; positivity
  have e := op3583_outer_comparison p hp (fun t => t^p) (fun t => (p:ℝ)*t^(p-1))
    h r s hr hs hrs
  change (X^p-Y^p)^2/(X^p*Y^p)<(r^p-s^p)^2/(r*s)^p at e
  rw [mul_pow] at e
  change r^p*s^p*PowerSweep.base (p*Real.log X) (p*Real.log Y) < _
  rw [PowerSweep.base,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log px,Real.exp_log py]
  field_simp at e ⊢
  linarith only [e]
