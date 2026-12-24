import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_reverse_arc

Topic: social_choice   Node: 69dae78d00dc

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77454, 77457 and 77461. See state/campaigns/condorcet_four_tools/clock_joint.md.

Bound an earlier survival in terms of its later value under the quadratic speed ceiling. For geometric time ratio 1+z through five, improve the linear denominator of the earlier reverse comparison by adding (533/10000)z squared divided by 1+z/2. The original denominator must be at least one half.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockEcho
noncomputable section
set_option maxHeartbeats 10000000
set_option maxRecDepth 24000

def bow : ℝ := 533/10000
def pivotDen (y z : ℝ) := (1+z/2)*(1-coeff y*z)+bow*z^2
def arcTop (y z : ℝ) := y+epsScale*cap (1-y)*(z*(1+z/2))/pivotDen y z
def arcWeight (z v : ℝ) := (1+z/2)*(1+v/2)-bow*z*v

lemma pivot_pos {y z : ℝ} (zl : 0 ≤ z) (hz : 1/2 ≤ 1-coeff y*z) :
    0 < pivotDen y z := by
  have h : 0 < 1-coeff y*z := by linarith
  unfold pivotDen bow
  positivity

lemma arc_speed {y z : ℝ} (u : 0 ≤ cap (1-y)) (zl : 0 ≤ z) (hz : 1/2 ≤ 1-coeff y*z) :
    cap (1-arcTop y z)*(pivotDen y z)^2 ≤ cap (1-y)*(1+z)*arcWeight z z := by
  let k : ℝ := ((269/500/ClockQuad.H*epsScale)^2-1)/4
  have kp : 0 ≤ k-3*bow := by norm_num [k,ClockQuad.H,epsScale,bow]
  have bp : 0 ≤ bow/4-bow^2 := by norm_num [bow]
  have e : cap (1-arcTop y z)*pivotDen y z^2 =
      cap (1-y)*((1+z)*arcWeight z z -
        z^2*((k-3*bow)*(1+z/2)^2+(bow/4-bow^2)*z^2)) := by
    have expand (a u t d r : ℝ) (hd : 0 < d) :
        cap (1-(a+t*u*r/d))*d^2 =
        cap (1-a)*d^2+accel a*t*u*r*d+461/1000/ClockQuad.H^2*(t*u*r)^2 := by
      unfold cap accel ClockQuad.H
      field_simp
      <;> ring
    rw [arcTop,expand _ _ _ _ _ (pivot_pos zl hz)]
    unfold k pivotDen arcWeight coeff accel cap ClockQuad.H epsScale bow
    ring
  rw [e,mul_assoc (cap (1-y)) (1+z)]
  apply mul_le_mul_of_nonneg_left _ u
  exact sub_le_self _ (mul_nonneg (sq_nonneg z) (add_nonneg
    (mul_nonneg kp (sq_nonneg _)) (mul_nonneg bp (sq_nonneg _))))

lemma arc_move {h y z v : ℝ} (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (yl : 58/100 ≤ y) (yh : y ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 4)
    (hz : 1/2 ≤ 1-coeff y*z) (vl : 0 ≤ v) (eq : v = z-h*(1+z)) :
    arcWeight z z*pivotDen y v ≤ epsScale*arcWeight z v*pivotDen y z := by
  obtain ⟨cp,cu,_⟩ := coeff_limits yl yh
  have vd : v ≤ z := eq.le.trans (sub_le_self _ (by positivity))
  have bv : 0 ≤ z-v := sub_nonneg.mpr vd
  have dv : z-v ≤ 5*h := by linarith only [eq,mul_le_mul_of_nonneg_left zh hp.le]
  have pw : 1 ≤ arcWeight z z := by
    unfold arcWeight bow
    linarith only [zl,sq_nonneg z]
  have loss : arcWeight z z-arcWeight z v ≤ 8*h := by
    have c : 1/2+z/4-bow*z ≤ 8/5 := by unfold bow; linarith
    unfold arcWeight
    linarith only [mul_le_mul_of_nonneg_left c bv,dv]
  have r : (1+1/10000000)*arcWeight z z ≤ epsScale*arcWeight z v := by
    unfold epsScale
    linarith only [hs,pw,loss]
  have d : 1/2 ≤ pivotDen y z := by
    have a := mul_le_mul_of_nonneg_left hz (show 0 ≤ 1+z/2 by positivity)
    unfold pivotDen bow
    linarith only [a,zl,sq_nonneg z]
  have du : pivotDen y v ≤ (1+1/10000000)*pivotDen y z := by
    have b := mul_le_mul cu (show 1+(z+v)/2 ≤ 5 by linarith) (by positivity) (by norm_num)
    have c : coeff y*(1+(z+v)/2)-1/2-bow*(z+v) ≤ 10 := by
      unfold bow
      linarith
    have g := mul_le_mul_of_nonneg_left c bv
    unfold pivotDen at d ⊢
    linarith only [d,g,dv,hs]
  exact (mul_le_mul_of_nonneg_left du (zero_le_one.trans pw)).trans
    (by rw [← mul_assoc,mul_comm (arcWeight z z)]
        exact mul_le_mul_of_nonneg_right r (by linarith only [d]))
end
end ClockEcho

namespace ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

lemma arc_tick {h y z v : ℝ} (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (yl : 58/100 ≤ y) (yh : y ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 4)
    (hz : 1/2 ≤ 1-coeff y*z) (vl : 0 ≤ v) (eq : v = z-h*(1+z)) :
    arcTop y v ≤ arcTop y z - h*cap (1-arcTop y z) := by
  obtain ⟨cp,_,u⟩ := coeff_limits yl yh
  have vd : v ≤ z := eq.le.trans (sub_le_self _ (by positivity))
  have dv := pivot_pos vl (show 1/2 ≤ 1-coeff y*v by
    linarith only [hz,mul_le_mul_of_nonneg_left vd cp])
  have dz := pivot_pos zl hz
  have b := mul_le_mul_of_nonneg_right (arc_speed u zl hz) dv.le
  have e := mul_le_mul_of_nonneg_left (arc_move hp hs yl yh zl zh hz vl eq)
    (mul_nonneg u (show 0 ≤ 1+z by linarith))
  have rate : cap (1-arcTop y z)*(pivotDen y v*pivotDen y z) ≤
      epsScale*cap (1-y)*(1+z)*arcWeight z v := by
    apply le_of_mul_le_mul_right _ dz
    linarith only [b,e]
  have step : (arcTop y z-arcTop y v)*(pivotDen y v*pivotDen y z) =
      h*epsScale*cap (1-y)*(1+z)*arcWeight z v := by
    have cancel (a b t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
        (y+a/t-(y+b/u))*(u*t) = a*u-b*t := by
      field_simp
      <;> ring
    rw [arcTop,arcTop,cancel _ _ _ _ dz dv]
    have e1 : z*(1+z/2)*pivotDen y v-v*(1+v/2)*pivotDen y z =
        h*(1+z)*arcWeight z v := by
      unfold pivotDen arcWeight
      rw [eq]
      ring
    linarith only [congrArg (fun r => epsScale*cap (1-y)*r) e1]
  apply le_of_mul_le_mul_right _ (mul_pos dv dz)
  linarith only [step,mul_le_mul_of_nonneg_left rate hp.le]
end
end ClockEcho

theorem condorcet_clock_reverse_arc (h : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (yl : 58/100 ≤ x n) (up : ∀ j ≤ n, x j ≤ 1)
    (step : ∀ j < n, x j - h*ClockEcho.cap (1-x j) ≤ x (j+1))
    (j : ℕ) (jn : j ≤ n) (z : ℝ) (zl : 0 ≤ z) (zh : z ≤ 4)
    (hz : 1/2 ≤ 1-ClockEcho.coeff (x n)*z)
    (time : (1+z)*(1-h)^n = (1-h)^j) :
    x j ≤ ClockEcho.arcTop (x n) z := by
  have po : 0 < 1-h := by linarith
  have p : 0 < (1-h)^n := pow_pos po n
  induction jn using Nat.decreasingInduction generalizing z with
  | self =>
    have e : z = 0 := by
      apply mul_right_cancel₀ p.ne'
      linarith only [time]
    simp [e,ClockEcho.arcTop]
  | of_succ j lt ih =>
    let v := z-h*(1+z)
    have t : (1+v)*(1-h)^n = (1-h)^(j+1) := by
      unfold v
      rw [pow_succ]
      linarith only [congrArg (· * (1-h)) time]
    have vl : 0 ≤ v := by
      have a : (1-h)^n ≤ (1-h)^(j+1) :=
        pow_le_pow_of_le_one po.le (by linarith) lt
      apply le_of_mul_le_mul_right _ p
      linarith only [t,a]
    have vz : v ≤ z := sub_le_self _ (mul_nonneg hp.le (by linarith))
    have vd := mul_le_mul_of_nonneg_left vz
      (ClockEcho.coeff_limits yl (up n le_rfl)).1
    have h1 := ih v vl (vz.trans zh) (by linarith) t
    have h2 := ClockEcho.arc_tick hp hs yl (up n le_rfl) zl zh hz vl (show v = _ from rfl)
    by_contra! a
    exact (not_lt_of_ge (((step j lt).trans h1).trans h2))
      (ClockEcho.strict_update _ _ _ a (up j lt.le) hp hs)
