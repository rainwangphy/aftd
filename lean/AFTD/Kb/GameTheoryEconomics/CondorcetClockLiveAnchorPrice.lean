import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetiredAnchorPrice

/-!
# condorcet_clock_live_anchor_price

Topic: social_choice   Node: ab3d5c56a02e

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77275, 77277, 77279–87 and state/campaigns/condorcet_four_tools/clock_after.md. This is a one-observation inequality.

For three private exponential inputs with initial activation probabilities at most .42, represented by a mixture of four binomial rows, take any common fast mass f and relative common readiness h between zero and 1−f/.42. Given the displayed prefix, suffix, fast cap and retention bounds, the variance-corrected marginal tangent is nonnegative at this observation, with weight 1.3 on signal variance. This includes a common input that retires before ringing.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def joint (z q i j k : ℝ) := q+i*z/2+j*z^2/3+k*z^3/4
def transfer (z w : ℝ) := 1-z+w/H*(24/100+225/1000*z)
def available (f : ℝ) (u : Row) := (1-f)*u.q+(1-H)*u.r
def lower (f : ℝ) (u : Row) := (1-f)*(u.y-u.r)+f*u.q
def supply (z w f : ℝ) (u : Row) :=
  (intercept z/(485/1000)-slope z)*amount f u + slope z*available f u +
    13/5*(w-H*tau z)^2

def payLive (pulse : Bool) (z w f : ℝ) (u : Row) (T : ℝ) : ℝ :=
  if pulse then
    K w * (supply z w f u-2*u.e-u.q) + J w*(lower f u-u.v+T) +
      13/10*(2*(1+z)*T-(1+z)^2*u.q) + transfer z w*u.e
  else
    K w * (supply z w f u-u.e) + J w*f*(u.v-u.y+u.r) -
      (1-f/H)*transfer z w*u.q

def live (pulse : Bool) (z w f q i j k : ℝ) :=
  payLive pulse z w f (row z q i j k) (joint z q i j k)

def liveHom (pulse : Bool) (z t w s f q i j k : ℝ) :=
  let u := row 1 q i j k
  let r := 96/100*t-6/10*z
  let h := (1460/1000*t-922/1000*r)/H
  let l := 999/1000*t^2-461/1000*r^2
  let x := (s-w)*s
  let y := x-(s-w/H)*(999/1000*s-461/1000*w/H)
  let rem := i*z*t^2+j*z^2*t/2+k*z^3/3
  let e := i*z*t^2+j*z^2*t+k*z^3
  let T := q*t^3+i*z*t^2/2+j*z^2*t/3+k*z^3/4
  let a := (t-z)*s+w/H*(24/100*t+225/1000*z)
  let P := x^2+2*x*y+3*y^2
  let D := (4*(x^2+x*y+y^2)-13/5*s^4)*s^2
  let b := ((l/(485/1000)-h*t)*t^2*amount f u +
      h*((1-f)*q*t^3+(1-H)*rem))*s^2 + (13/5)*(w*t-s*H*r)^2*t^2
  if pulse then
    P*(b-(2*e+q*t^3)*t*s^2) + D*t*((1-f)*(u.y*t^3-rem)+(f*q-u.v)*t^3+T) +
      (13/10)*(2*(t+z)*T-(t+z)^2*q*t^2)*s^6 + a*e*s^5
  else
    P*(b-e*t*s^2) + D*f*t*((u.v-u.y)*t^3+rem) - (1-f/H)*a*q*t^3*s^5

lemma liveHom_one (pulse : Bool) (z w f q i j k : ℝ) :
    liveHom pulse z 1 w 1 f q i j k = live pulse z w f q i j k := by
  unfold liveHom live
  dsimp only [payLive, supply, available, J, K, U, lower, slope, intercept, tau, joint, transfer,
    amount, row]
  split <;> ring
end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000


lemma d_false_zero_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w 0 1 0 0 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom false a (a+b) (H*u) (u+v) 0 1 0 0 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_false_zero_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w H 1 0 0 0 := by
  have h := c_zero_H z w zl zh wl wh
  convert h using 1
  simp only [live, payLive, Bool.false_eq_true, ↓reduceIte, supply, available, charge, remaining,
    zero, div_self (by norm_num [H] : H ≠ 0), sub_self, zero_mul, sub_zero,
    mul_add]
  <;> ring

lemma d_false_one_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w 0 (1-H) H 0 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom false a (a+b) (H*u) (u+v) 0 (1-H) H 0 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_false_one_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w H (1-H) H 0 0 := by
  have h := c_one_H z w zl zh wl wh
  convert h using 1
  simp only [live, payLive, Bool.false_eq_true, ↓reduceIte, supply, available, charge, remaining,
    one, div_self (by norm_num [H] : H ≠ 0), sub_self, zero_mul, sub_zero,
    mul_add]
  <;> ring

lemma d_false_two_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w 0 ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom false a (a+b) (H*u) (u+v) 0 ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_false_two_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w H ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
  have h := c_two_H z w zl zh wl wh
  convert h using 1
  simp only [live, payLive, Bool.false_eq_true, ↓reduceIte, supply, available, charge, remaining,
    two, div_self (by norm_num [H] : H ≠ 0), sub_self, zero_mul, sub_zero,
    mul_add]
  <;> ring

lemma d_false_three_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w 0 ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
  rw [← liveHom_one]
  rcases le_total w (H/2) with lo|hi
  · have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        0 ≤ liveHom false a (a+b) (H*u/2) (u+v) 0 ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
      simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
      ring_nf
      positivity
    have key := pos z (1-z) (2*w/H) (1-2*w/H) zl (by linarith)
      (by unfold H at *; linarith) (by unfold H at *; linarith)
    convert key using 2 <;> (try unfold H) <;> ring
  · have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        0 ≤ liveHom false a (a+b) (H*(u+v/2)) (u+v) 0 ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
      simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
      ring_nf
      positivity
    have key := pos z (1-z) (2*w/H-1) (2-2*w/H) zl (by linarith)
      (by unfold H at *; linarith) (by unfold H at *; linarith)
    convert key using 2 <;> (try unfold H) <;> ring

lemma d_false_three_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live false z w H ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
  have h := c_three_H z w zl zh wl wh
  convert h using 1
  simp only [live, payLive, Bool.false_eq_true, ↓reduceIte, supply, available, charge, remaining,
    three, div_self (by norm_num [H] : H ≠ 0), sub_self, zero_mul, sub_zero,
    mul_add]
  <;> ring

end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000


lemma d_true_zero_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w 0 1 0 0 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) 0 1 0 0 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_zero_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w H 1 0 0 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) H 1 0 0 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_one_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w 0 (1-H) H 0 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) 0 (1-H) H 0 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_one_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w H (1-H) H 0 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) H (1-H) H 0 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_two_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w 0 ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) 0 ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_two_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w H ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) H ((1-H)^2) (2*H*(1-H)) (H^2) 0 := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_three_0 (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w 0 ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
  rw [← liveHom_one]
  have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      0 ≤ liveHom true a (a+b) (H*u) (u+v) 0 ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
    simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
    ring_nf
    positivity
  have key := pos z (1-z) (w/H) (1-w/H) zl (by linarith)
    (by unfold H at *; linarith) (by unfold H at *; linarith)
  convert key using 2 <;> (try unfold H) <;> ring

lemma d_true_three_H (z w : ℝ) (zl : 0 ≤ z) (zh : z ≤ 1) (wl : 0 ≤ w) (wh : w ≤ H) :
    0 ≤ live true z w H ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
  rw [← liveHom_one]
  rcases le_total w (H/2) with lo|hi
  · have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        0 ≤ liveHom true a (a+b) (H*u/2) (u+v) H ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
      simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
      ring_nf
      positivity
    have key := pos z (1-z) (2*w/H) (1-2*w/H) zl (by linarith)
      (by unfold H at *; linarith) (by unfold H at *; linarith)
    convert key using 2 <;> (try unfold H) <;> ring
  · have pos (a b u v : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) :
        0 ≤ liveHom true a (a+b) (H*(u+v/2)) (u+v) H ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3) := by
      simp only [liveHom, row, amount, H, Bool.false_eq_true, ↓reduceIte]
      ring_nf
      positivity
    have key := pos z (1-z) (2*w/H-1) (2-2*w/H) zl (by linarith)
      (by unfold H at *; linarith) (by unfold H at *; linarith)
    convert key using 2 <;> (try unfold H) <;> ring

end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 40000000
set_option maxRecDepth 24000


def share (a b c d z : ℝ) :=
  a*joint z 1 0 0 0 + b*joint z (1-H) H 0 0 +
    c*joint z ((1-H)^2) (2*H*(1-H)) (H^2) 0 +
    d*joint z ((1-H)^3) (3*H*(1-H)^2) (3*H^2*(1-H)) (H^3)

lemma payInter (pulse : Bool) (z w f : ℝ) (fl : 0 ≤ f) (fh : f ≤ H) (u : Row) (t : ℝ)
    (l : 0 ≤ payLive pulse z w 0 u t) (r : 0 ≤ payLive pulse z w H u t) :
    0 ≤ payLive pulse z w f u t := by
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr fh) l) (mul_nonneg fl r)
  have e : (H-f)*payLive pulse z w 0 u t + f*payLive pulse z w H u t =
      H*payLive pulse z w f u t := by
    cases pulse <;> simp only [payLive, supply, lower, amount, available, H,
      Bool.false_eq_true, ↓reduceIte] <;> ring
  exact nonneg_of_mul_nonneg_right (e ▸ h) (by norm_num [H] : 0 < H)

lemma payMixed (pulse : Bool) {z w f a b c d : ℝ} (zl : 0 ≤ z) (zh : z ≤ 1)
    (wl : 0 ≤ w) (wh : w ≤ H) (fl : 0 ≤ f) (fh : f ≤ H)
    (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c) (dl : 0 ≤ d) (tot : a+b+c+d=1) :
    0 ≤ payLive pulse z w f (mix a b c d (zero z) (one z) (two z) (three z))
      (share a b c d z) := by
  have atRow (u v x t : Row) (i j k m : ℝ) :
      payLive pulse z w f (mix a b c d u v x t) (a*i+b*j+c*k+d*m) =
        a*payLive pulse z w f u i+b*payLive pulse z w f v j+
        c*payLive pulse z w f x k+d*payLive pulse z w f t m := by
    have adj := congrArg (fun r => r*(K w*((13/5)*(w-H*tau z)^2))) tot
    cases pulse <;> simp only [payLive, supply, lower, amount, available, mix,
      Bool.false_eq_true, ↓reduceIte] <;> linarith only [adj]
  unfold share
  rw [atRow]
  refine add_nonneg (add_nonneg (add_nonneg (mul_nonneg al ?_) (mul_nonneg bl ?_))
    (mul_nonneg cl ?_)) (mul_nonneg dl ?_)
  · cases pulse
    · exact payInter false z w f fl fh _ _ (d_false_zero_0 z w zl zh wl wh)
        (d_false_zero_H z w zl zh wl wh)
    · exact payInter true z w f fl fh _ _ (d_true_zero_0 z w zl zh wl wh)
        (d_true_zero_H z w zl zh wl wh)
  · cases pulse
    · exact payInter false z w f fl fh _ _ (d_false_one_0 z w zl zh wl wh)
        (d_false_one_H z w zl zh wl wh)
    · exact payInter true z w f fl fh _ _ (d_true_one_0 z w zl zh wl wh)
        (d_true_one_H z w zl zh wl wh)
  · cases pulse
    · exact payInter false z w f fl fh _ _ (d_false_two_0 z w zl zh wl wh)
        (d_false_two_H z w zl zh wl wh)
    · exact payInter true z w f fl fh _ _ (d_true_two_0 z w zl zh wl wh)
        (d_true_two_H z w zl zh wl wh)
  · cases pulse
    · exact payInter false z w f fl fh _ _ (d_false_three_0 z w zl zh wl wh)
        (d_false_three_H z w zl zh wl wh)
    · exact payInter true z w f fl fh _ _ (d_true_three_0 z w zl zh wl wh)
        (d_true_three_H z w zl zh wl wh)

end
end ClockAfter

namespace ClockAfter
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

lemma payment (z w f p h t L : ℝ) (u : Row)
    (zl : 0 ≤ z) (zh : z ≤ 1)
    (wl : 0 ≤ w) (wh : w ≤ H) (fl : 0 ≤ f) (fh : f ≤ H) (pp : 0 < p)
    (hl : 0 ≤ h) (hu : h ≤ 1-f/H)
    (eq : 0 ≤ u.e) (qn : 0 ≤ u.q)
    (lv : lower f u ≤ L) (uv : L + remaining f u ≤ amount f u)
    (ts : p*supply z w f u ≤ U w)
    (c0 : 0 ≤ payLive false z w f u t) (c1 : 0 ≤ payLive true z w f u t) :
    0 ≤ K w*((u.e+h*u.q)*U w-p*(u.e^2+h*u.q*(2*u.e+u.q))) +
      J w*p*(u.e*f*((u.v-L)/(1-f)) + h*u.q*(L-u.v+t)) + 13/10*p*h*t^2 := by
  obtain ⟨jn,kn⟩ := signs w wl wh
  have tr : 0 ≤ transfer z w := by
    unfold transfer H
    have az := sub_nonneg.mpr zh
    positivity
  have gap : u.v-u.y+u.r ≤ (u.v-L)/(1-f) := by
    rw [le_div_iff₀ (by unfold H at fh; linarith : 0 < 1-f)]
    unfold remaining amount at uv
    linarith only [uv]
  have ge := mul_le_mul_of_nonneg_left gap
    (mul_nonneg (mul_nonneg jn pp.le) (mul_nonneg eq fl))
  have gl := mul_le_mul_of_nonneg_left lv
    (mul_nonneg (mul_nonneg jn pp.le) (mul_nonneg hl qn))
  have gt := mul_le_mul_of_nonneg_left ts
    (mul_nonneg kn.le (add_nonneg eq (mul_nonneg hl qn)))
  have pay := mul_nonneg (mul_nonneg (mul_nonneg pp.le eq) qn)
    (mul_nonneg tr (sub_nonneg.mpr hu))
  simp only [payLive, Bool.false_eq_true, ↓reduceIte] at c0 c1
  linarith only [ge,gl,gt,pay,mul_nonneg (mul_nonneg pp.le eq) c0,
    mul_nonneg (mul_nonneg pp.le (mul_nonneg hl qn)) c1,
    mul_nonneg (mul_nonneg pp.le hl) (sq_nonneg (t-(1+z)*u.q))]

lemma price (z f L p h t W : ℝ) (u : Row)
    (zl : 0 ≤ z) (zh : z ≤ 1) (fl : 0 ≤ f) (fh : f ≤ H)
    (pp : 0 < p) (pu : p ≤ 1) (wl : 0 ≤ p*L) (wh : p*L ≤ H)
    (hl : 0 ≤ h) (hu : h ≤ 1-f/H) (wp : 0 < W)
    (eq : 0 ≤ u.e) (qn : 0 ≤ u.q)
    (lv : lower f u ≤ L) (uv : L + remaining f u ≤ amount f u)
    (low : 68/100 ≤ amount f u)
    (le : W ≤ amount f u) (aw : L+available f u ≤ W)
    (budget : p*W ≤ target - (249/1000)*room ∨ p*(W-room) ≤ target-room)
    (c0 : 0 ≤ payLive false z (p*L) f u t) (c1 : 0 ≤ payLive true z (p*L) f u t) :
    0 ≤ K (p*L)*((u.e+h*u.q)*U (p*L)-p*(u.e^2+h*u.q*(2*u.e+u.q))) +
      J (p*L)*p*(u.e*f*((u.v-L)/(1-f)) + h*u.q*(L-u.v+t)) + 13/10*p*h*t^2 := by
  refine payment z (p*L) f p h t L u zl zh wl wh fl fh pp hl hu eq qn lv uv ?_ c0 c1
  obtain ⟨_,_,gn⟩ := affine z zl zh
  have ts := lower_tangent z L p (amount f u) W zl zh pp pu wp low le budget
  unfold supply
  linarith only [ts,mul_le_mul_of_nonneg_left aw (mul_nonneg pp.le gn)]
end
end ClockAfter

theorem condorcet_clock_live_anchor_price (z f L W p h a b c d : ℝ)
    (zl : 0 ≤ z) (zh : z ≤ 1) (fl : 0 ≤ f) (fh : f ≤ 21/50)
    (pp : 0 < p) (pu : p ≤ 1) (wl : 0 ≤ p*L) (wh : p*L ≤ 21/50)
    (hl : 0 ≤ h) (hu : h ≤ 1-f/(21/50)) (wp : 0 < W)
    (al : 0 ≤ a) (bl : 0 ≤ b) (cl : 0 ≤ c) (dl : 0 ≤ d) (tot : a+b+c+d=1) :
    let u := ClockAfter.mix a b c d (ClockAfter.zero z) (ClockAfter.one z)
      (ClockAfter.two z) (ClockAfter.three z)
    let t := ClockAfter.share a b c d z
    ClockAfter.lower f u ≤ L →
    L + ClockAfter.remaining f u ≤ ClockAfter.amount f u →
    W ≤ ClockAfter.amount f u → L+ClockAfter.available f u ≤ W →
    (p*W ≤ ClockAfter.target - (249/1000)*ClockAfter.room ∨
      p*(W-ClockAfter.room) ≤ ClockAfter.target-ClockAfter.room) →
    0 ≤ ClockAfter.K (p*L)*((u.e+h*u.q)*ClockAfter.U (p*L)-p*(u.e^2+h*u.q*(2*u.e+u.q))) +
      ClockAfter.J (p*L)*p*(u.e*f*((u.v-L)/(1-f)) + h*u.q*(L-u.v+t)) +
      13/10*p*h*t^2 := by
  intro u t lv uv le aw fee
  refine ClockAfter.price z f L p h t W u zl zh fl fh pp pu wl wh hl hu wp ?_ ?_ lv uv
    (ClockAfter.amount_low z f fl fh a b c d al bl cl dl tot) le aw fee
    (ClockAfter.payMixed false zl zh wl wh fl fh al bl cl dl tot)
    (ClockAfter.payMixed true zl zh wl wh fl fh al bl cl dl tot)
  all_goals
    have hp : 0 ≤ ClockAfter.H := by norm_num [ClockAfter.H]
    have hn : 0 ≤ 1-ClockAfter.H := by norm_num [ClockAfter.H]
    dsimp only [u, ClockAfter.mix, ClockAfter.zero, ClockAfter.one, ClockAfter.two,
      ClockAfter.three, ClockAfter.row]
    positivity
