import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockElapsedFloor
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_reverse_bound

Topic: social_choice   Node: 27b8dae61f96

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77379, 77381 and 77382, state/campaigns/condorcet_four_tools/clock_recovery.md.

For a survival sequence below one dropping no faster than the quadratic ceiling, each earlier survival is at most the specified rational function of the final survival and the geometric time ratio, provided the denominator is at least one half and the excess ratio at most four.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

open ClockQuad
namespace ClockEcho
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def accel (y : ℝ) := 146/100/ClockQuad.H-2*(461/1000)/ClockQuad.H^2*(1-y)
def epsScale : ℝ := 1000001/1000000
def coeff (y : ℝ) := (accel y*epsScale-1)/2

lemma coeff_limits {y : ℝ} (yl : 58/100 ≤ y) (yh : y ≤ 1) :
    0 ≤ coeff y ∧ coeff y ≤ 2 ∧ 0 ≤ cap (1-y) := by
  unfold coeff accel epsScale cap ClockQuad.H
  refine ⟨by linarith,by linarith,mul_nonneg (by linarith) (by linarith)⟩

lemma strict_update (a x h : ℝ) (ax : a < x) (xu : x ≤ 1)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1) :
    a-h*cap (1-a) < x-h*cap (1-x) := by
  have z : (1-x)+(1-a) ≥ 0 := by linarith
  have v : 0 < 1-h*((1460/1000)/ClockQuad.H-(461/1000)/ClockQuad.H^2*((1-x)+(1-a))) := by
    unfold ClockQuad.H
    linarith only [mul_nonneg hp.le z,hs]
  unfold cap ClockQuad.H
  unfold ClockQuad.H at v
  linarith only [mul_pos (sub_pos.mpr ax) v]

def roof (y z : ℝ) := y+epsScale*cap (1-y)*z/(1-coeff y*z)

lemma rate_roof (y z : ℝ) (d : 0 < 1-coeff y*z) (u : 0 ≤ cap (1-y)) :
    cap (1-roof y z)*(1-coeff y*z)^2 ≤ cap (1-y)*(1+z) := by
  let k : ℝ := ((269/500/ClockQuad.H*epsScale)^2-1)/4
  have kp : 0 ≤ k := by norm_num [k,ClockQuad.H,epsScale]
  have e : cap (1-roof y z)*(1-coeff y*z)^2 = cap (1-y)*(1+z-k*z^2) := by
    have expand (a u t d : ℝ) (hd : 0 < d) :
        cap (1-(a+t*u*z/d))*d^2 =
        cap (1-a)*d^2+accel a*t*u*z*d+461/1000/ClockQuad.H^2*(t*u*z)^2 := by
      unfold cap accel ClockQuad.H
      field_simp
      <;> ring
    rw [roof,expand _ _ _ _ d]
    unfold k coeff accel cap ClockQuad.H epsScale
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg kp (sq_nonneg z))) u

lemma reverse_tick {h y z v : ℝ} (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (yl : 58/100 ≤ y) (yh : y ≤ 1) (zl : 0 ≤ z) (zh : z ≤ 4)
    (hz : 1/2 ≤ 1-coeff y*z) (eq : v = z-h*(1+z)) :
    roof y v ≤ roof y z - h*cap (1-roof y z) := by
  obtain ⟨cp,cu,u⟩ := coeff_limits yl yh
  have de : 1-coeff y*v = 1-coeff y*z + h*coeff y*(1+z) := by rw [eq]; ring
  have d : 0 < 1-coeff y*z := by linarith
  have r : 0 < 1-coeff y*v := by rw [de]; positivity
  have bound : 1-coeff y*v ≤ epsScale*(1-coeff y*z) := by
    have a := mul_le_mul_of_nonneg_left (mul_le_mul cu (show 1+z ≤ 5 by linarith)
      (by linarith) (by norm_num)) hp.le
    rw [de]
    unfold epsScale
    linarith only [hs,hz,a]
  have b := mul_le_mul_of_nonneg_right (rate_roof y z d u) r.le
  have e := mul_le_mul_of_nonneg_left bound (mul_nonneg u (show 0 ≤ 1+z by linarith))
  have rate : cap (1-roof y z)*((1-coeff y*v)*(1-coeff y*z)) ≤ epsScale*cap (1-y)*(1+z) := by
    apply le_of_mul_le_mul_right _ d
    linarith only [b,e]
  have step : (roof y z-roof y v)*((1-coeff y*v)*(1-coeff y*z)) =
      h*epsScale*cap (1-y)*(1+z) := by
    have cancel (a b t u : ℝ) (ht : 0 < t) (hu : 0 < u) :
        (y+a/t-(y+b/u))*(u*t) = a*u-b*t := by
      field_simp
      <;> ring
    rw [roof,roof,cancel _ _ _ _ d r,eq]
    ring
  apply le_of_mul_le_mul_right _ (mul_pos r d)
  linarith only [step,mul_le_mul_of_nonneg_left rate hp.le]

end
end ClockEcho

theorem condorcet_clock_reverse_bound (h : ℝ) (n : ℕ) (x : ℕ → ℝ)
    (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (yl : 58/100 ≤ x n) (up : ∀ j ≤ n, x j ≤ 1)
    (step : ∀ j < n, x j - h*ClockEcho.cap (1-x j) ≤ x (j+1))
    (j : ℕ) (jn : j ≤ n) (z : ℝ) (zl : 0 ≤ z) (zh : z ≤ 4)
    (hz : 1/2 ≤ 1-ClockEcho.coeff (x n)*z)
    (time : (1+z)*(1-h)^n = (1-h)^j) :
    x j ≤ ClockEcho.roof (x n) z := by
  have po : 0 < 1-h := by linarith
  have p : 0 < (1-h)^n := pow_pos po n
  induction jn using Nat.decreasingInduction generalizing z with
  | self =>
    have e : z = 0 := by
      apply mul_right_cancel₀ p.ne'
      linarith only [time]
    simp [e,ClockEcho.roof]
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
    have h2 := ClockEcho.reverse_tick hp hs yl (up n le_rfl) zl zh hz (show v = _ from rfl)
    by_contra! a
    exact (not_lt_of_ge (((step j lt).trans h1).trans h2))
      (ClockEcho.strict_update _ _ _ a (up j lt.le) hp hs)
