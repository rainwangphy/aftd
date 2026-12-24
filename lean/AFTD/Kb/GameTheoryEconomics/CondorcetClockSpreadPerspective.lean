import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration

/-!
# condorcet_clock_spread_perspective

Topic: social_choice   Node: ef60cf824ffa

Provenance: helper lemma. OP-4157, IN-2719. Experiments 77469, 77482 and 77484. The joint interpolation of state/campaigns/condorcet_four_tools/clock_joint.md needs separate convexity after improving the suffix.

Fix the mean v of three normalized survivals with v at least .58, and the sum t of their squared deviations from v. For the fourth observation interpolate both the scale and the scale times the mean of all four, keeping that mean in [.58,1]. Then the scale times R at the mean less the scaled variance correction is convex under this interpolation.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

namespace ClockMean
noncomputable section
open ClockQuad
set_option maxHeartbeats 12000000
set_option maxRecDepth 24000

def strength (a t : ℝ) := t/10 + 3/10*(a-L*t)

def stiff (a b t : ℝ) := 12*(b-a)^2*(strength b t + 3/5*(a-L*t))*t^4

lemma stiff_both (u d v : ℝ) (hu : 0 ≤ u) (hd : 0 ≤ d) (hv : 0 ≤ v) :
    let t := u+d+v
    let a := L*t+H*u
    let b := a+H*d
    0 ≤ R b t - R a t - H*d*Q a t - stiff a b t ∧
    0 ≤ R a t - R b t + H*d*Q b t - stiff b a t := by
  dsimp only [R,Q,C,V,H,shape,ClockQuad.tail,stiff,strength,L]
  constructor <;> ring_nf <;> positivity

lemma stiff_lines {a b : ℝ} (ha : L ≤ a) (hb : b ≤ 1) (ab : a ≤ b) :
    R a 1 + (b-a)*Q a 1 + stiff a b 1 ≤ R b 1 ∧
    R b 1 + (a-b)*Q b 1 + stiff b a 1 ≤ R a 1 := by
  have t := stiff_both ((a-L)/H) ((b-a)/H) ((1-b)/H)
    (div_nonneg (sub_nonneg.mpr ha) (by norm_num [H]))
    (div_nonneg (sub_nonneg.mpr ab) (by norm_num [H]))
    (div_nonneg (sub_nonneg.mpr hb) (by norm_num [H]))
  dsimp only at t
  rw [show (a-L)/H+(b-a)/H+(1-b)/H=1 by unfold H L; ring,
    show L*1+H*((a-L)/H)=a by unfold H; ring,
    show H*((b-a)/H)=b-a by unfold H; ring, show a+(b-a)=b by ring] at t
  exact ⟨by linarith only [t.1],by linarith only [t.2]⟩

def varianceLoss (v t a : ℝ) := R a 1 - strength a 1*(t+12*(a-v)^2)
def varianceSlope (v t a : ℝ) := Q a 1 -
  (3/10*(t+12*(a-v)^2)+24*strength a 1*(a-v))

lemma variance_support {a b v : ℝ} (t : ℝ) (ha : L ≤ a) (ua : a ≤ 1)
    (hb : L ≤ b) (ub : b ≤ 1) (hv : L ≤ v) :
    varianceLoss v t a + (b-a)*varianceSlope v t a ≤ varianceLoss v t b := by
  have h : R a 1 + (b-a)*Q a 1 + stiff a b 1 ≤ R b 1 := by
    rcases le_total a b with c|c
    · exact (stiff_lines ha ub c).1
    · exact (stiff_lines hb ua c).2
  have p := mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg (b-a))
  unfold stiff strength at h
  unfold varianceLoss varianceSlope strength
  linarith only [h,p]
end
end ClockMean

open ClockMean ClockQuad
set_option maxHeartbeats 5000000

theorem condorcet_clock_spread_perspective {a b m p q s r v : ℝ} (t : ℝ)
    (ha : L ≤ a) (ua : a ≤ 1) (hb : L ≤ b) (ub : b ≤ 1)
    (hm : L ≤ m) (um : m ≤ 1) (hv : L ≤ v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (ur : r ≤ 1)
    (scale : s = (1-r)*p+r*q) (total : s*m = (1-r)*(p*a)+r*(q*b)) :
    s * varianceLoss v t m ≤ (1-r)*(p*varianceLoss v t a)+r*(q*varianceLoss v t b) := by
  have h := mul_le_mul_of_nonneg_left (variance_support t hm um ha ua hv)
    (mul_nonneg (sub_nonneg.mpr ur) hp)
  have k := mul_le_mul_of_nonneg_left (variance_support t hm um hb ub hv)
    (mul_nonneg hr hq)
  have z := congrArg (fun u => u*varianceSlope v t m) total
  rw [scale] at z ⊢
  linarith only [h,k,z]
