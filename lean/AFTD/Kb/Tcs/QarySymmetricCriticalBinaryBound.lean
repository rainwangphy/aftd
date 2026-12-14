import AFTD.Prelude
import AFTD.Kb.Tcs.JeffreysErasedBinaryPowerContraction
import AFTD.Kb.Tcs.QarySymmetricCriticalOrder

/-!
# qary_symmetric_critical_binary_bound

Topic: information   Node: 5300a4c705f5

Provenance: original. Related work: AFTD argument for OP-3413, arXiv:2612.13851, Conjecture 1, Theorem 3 and Appendix C. The paper proves strict excess above the critical order and gives a reduction to binary inputs. This is the missing upper estimate on those inputs.

Suppose q≥3 is a natural number, u,v are positive unequal reals with v+(q−1)u=1 and 1<p≤qary_symmetric_critical_order q v u. Set h=v+u and r=(v−u)/h. For distinct real a,b in (−1,1), define S(x,y)=((1+x)/2)^p ((1+y)/2)^(1−p)+((1−x)/2)^p ((1−y)/2)^(1−p). Then log(1−h+h S(ra,rb))+log(1−h+h S(rb,ra)) ≤ ((v−u)²/(v+u)) (log S(a,b)+log S(b,a)).
-/

theorem qary_symmetric_critical_binary_bound
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v)
    (hsum : v + (q - 1 : ℝ) * u = 1) (p : ℝ) (hp : 1 < p)
    (hc : p ≤ qary_symmetric_critical_order q v u)
    (a b : ℝ) (al : -1 < a) (au : a < 1) (bl : -1 < b) (bu : b < 1) (ne : a ≠ b) :
    let h := v+u
    let r := (v-u)/h
    let S := fun x y : ℝ => ((1+x)/2)^p * ((1+y)/2)^(1-p) +
      ((1-x)/2)^p * ((1-y)/2)^(1-p)
    Real.log (1-h+h*S (r*a) (r*b)) + Real.log (1-h+h*S (r*b) (r*a)) ≤
      (v-u)^2/(v+u)*(Real.log (S a b)+Real.log (S b a)) := by
  have q3 : (3:ℝ) ≤ q := by exact_mod_cast hq
  have q2 : 0 < (q:ℝ)-2 := by linarith
  have hs : 0 < v+u := by positivity
  have ht : v+u < 1 := by linarith [mul_pos q2 hu]
  have rp : 0 < |v-u|/(v+u) := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) hs
  have ru : |v-u|/(v+u) < 1 := (div_lt_one hs).mpr (abs_lt.mpr ⟨by linarith,by linarith⟩)
  let k := (2*p-1)^2-1
  let D := 8*v+3*((q:ℝ)-2)*(v-u)^2
  have dp : 0 < D := by unfold D; positivity
  have ks : k*D ≤ 16*v := by
    change p ≤ 1/2*(1+Real.sqrt (1+16*v/D)) at hc
    have l : (2*p-1)^2 ≤ (Real.sqrt (1+16*v/D))^2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    rw [Real.sq_sqrt (by positivity)] at l
    exact (le_div_iff₀ dp).mp (by unfold k; linarith)
  have key : 3*(1-(v+u))*k*(|v-u|/(v+u))^2 ≤ 2*(3-(2*p-1)^2)*(1-(|v-u|/(v+u))^2) := by
    rw [div_pow,sq_abs,show 1-(v+u)=((q:ℝ)-2)*u by linarith]
    rw [show 3-(2*p-1)^2=2-k by unfold k; ring]
    field_simp
    unfold D at ks
    linarith only [mul_le_mul_of_nonneg_right ks hu.le]
  have e := jeffreys_erased_binary_power_contraction p _ _ hp hs ht rp ru key a b al au bl bu ne
  rw [show (v+u)*(|v-u|/(v+u))^2 = (v-u)^2/(v+u) by rw [div_pow,sq_abs]; field_simp] at e
  rcases le_total 0 (v-u) with h|h
  · rw [abs_of_nonneg h] at e
    exact e
  rw [abs_of_nonpos h,neg_div,neg_mul,neg_mul] at e
  have inv (x y : ℝ) : ErasedBinary.pair p (-x) (-y) = ErasedBinary.pair p x y := by
    unfold ErasedBinary.pair
    rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_neg_eq_add,sub_neg_eq_add,add_comm]
  let r := (v-u)/(v+u)
  change Real.log (1-(v+u)+(v+u)*ErasedBinary.pair p (-(r*a)) (-(r*b))) +
    Real.log (1-(v+u)+(v+u)*ErasedBinary.pair p (-(r*b)) (-(r*a))) ≤ _ at e
  rw [inv,inv] at e
  exact e
