import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockWaitingGain
import AFTD.Kb.GameTheoryEconomics.CondorcetClockMinimumCredit
import AFTD.Kb.GameTheoryEconomics.CondorcetClockForwardGap
import AFTD.Kb.GameTheoryEconomics.CondorcetClockProductComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetClockIidCalibration
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSpreadSuffix
import AFTD.Kb.GameTheoryEconomics.CondorcetClockScaledSuffix

/-!
# condorcet_clock_waiting_suffix

Topic: social_choice   Node: d7c01f6791b2

Provenance: helper lemma. OP-4157, IN-2737. Forward payment for condorcet_clock_private_drift. See state/campaigns/condorcet_four_tools/clock_duration.md, experiments 77793, 77798 and 77804.

For any d from zero to .4 the credit of the suffix is bounded below by the spread prediction plus an explicit polynomial payment for excess common inactivity, up to four ticks of error. The payment is affine in the common inactive lower bound B and separately affine in the three private initial survivals.
-/

open ClockQuad ClockRace ClockMean ClockBand Finset
namespace ClockWait
open ClockEcho ClockBand ClockRace ClockMean Finset
noncomputable section
set_option maxHeartbeats 8000000

def area (Y B d : ℝ) := waitCost Y B*(d^2/2-12/5*d^3/3) -
  bend Y B*(d^3/3-12/5*d^4/4)

lemma area_step {Y B t h : ℝ} (yl : L ≤ Y) (yu : Y ≤ 1) (b : B ≤ L)
    (ef : Y-ClockEcho.cap (1-Y) ≤ B) (nt : 0 ≤ t) (ut : t ≤ 2/5) (ph : 0 ≤ h) (sh : h ≤ 1/10) :
    area Y B (t+h) ≤ area Y B t + h*bonus Y B t + 4*h^2 := by
  have d0 := (coeff_limits yl yu).2.2
  have d1 : ClockEcho.cap (1-Y) ≤ 1 := by
    have q := (ClockRace.goodInput Y yl yu).1
    unfold ClockRace.inactive at q
    rw [fact] at q
    unfold ClockEcho.cap
    unfold ClockRace.norm shape at q
    unfold H at q ⊢
    linarith only [q,yu]
  have a : 0 ≤ waitCost Y B := by unfold waitCost; linarith
  have a1 : waitCost Y B ≤ 1 := by unfold waitCost; linarith
  have h0 : 0 ≤ accel Y-1 := by unfold accel H; unfold L at yl; linarith
  have h1 : accel Y-1 ≤ 3 := by unfold accel H; unfold L at yl; linarith
  have k0 : 0 ≤ bend Y B := by
    unfold bend
    exact div_nonneg (add_nonneg a (mul_nonneg h0 d0)) (by norm_num)
  have k1 : bend Y B ≤ 2 := by
    unfold bend
    linarith only [a1,mul_le_mul h1 d1 d0 (by norm_num : (0:ℝ) ≤ 3)]
  have g : 3/2*t^2+t*h+h^2/4 ≤ 3/10 := by
    linarith only [mul_le_mul ut ut nt (by norm_num : (0:ℝ) ≤ 2/5),
      mul_le_mul ut sh ph (by norm_num : (0:ℝ) ≤ 2/5),
      mul_le_mul sh sh ph (by norm_num : (0:ℝ) ≤ 1/10)]
  have z : waitCost Y B/2 - (bend Y B+12/5*waitCost Y B)*(t+h/3) +
      12/5*bend Y B*(3/2*t^2+t*h+h^2/4) ≤ 4 := by
    linarith only [a1,mul_nonneg (add_nonneg k0 (mul_nonneg (by norm_num : (0:ℝ) ≤ 12/5) a))
      (show 0 ≤ t+h/3 by positivity),mul_le_mul k1 g (by positivity) (by norm_num : (0:ℝ) ≤ 2)]
  unfold area bonus recovery
  linarith only [mul_le_mul_of_nonneg_left z (sq_nonneg h)]

lemma extra_le {x : Profile} (u : x ≤ 1) : extra x ≤ 1 := by
  unfold extra L
  linarith only [show x 1 ≤ 1 from u 1,show x 2 ≤ 1 from u 2,show x 3 ≤ 1 from u 3]

lemma area_sum {B h : ℝ} (hp : 0 < h) (hs : h ≤ 1/10) (hb : B ≤ L) {x : Profile}
    (l : low ≤ x) (u : x ≤ 1) (e : ClockRace.floor x 0 ≤ B) (m : ℕ) (sm : m*h ≤ 2/5) :
    extra x * area (x 0) B (m*h) ≤
      (∑ j ∈ range m, h*gain h B x j) + (m*h)*(4*h) := by
  induction m with
  | zero => simp [area]
  | succ m ih =>
    rw [Nat.cast_succ] at sm ⊢
    have vm : (m:ℝ)*h ≤ 2/5 := by linarith
    have old := ih vm
    rw [fast0] at e
    have a := area_step (l 0) (u 0) hb e (by positivity : (0:ℝ) ≤ m*h) vm hp.le hs
    have t : extra x * bonus (x 0) B (m*h) ≤ gain h B x m := by
      rw [gain,if_pos vm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (extra_nn l)
    rw [sum_range_succ,add_mul,one_mul]
    linarith only [old,mul_le_mul_of_nonneg_left a (extra_nn l),
      mul_le_mul_of_nonneg_left t hp.le,mul_le_mul_of_nonneg_right (extra_le u) (sq_nonneg h)]

end
end ClockWait
open ClockWait ClockRace ClockMean ClockBand ClockEcho Finset
set_option maxHeartbeats 7000000

theorem condorcet_clock_waiting_suffix
    (h B d : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (hb : B ≤ L)
    (dp : 0 ≤ d) (du : d ≤ 2/5)
    (x z : ℕ → Profile) (n : ℕ)
    (xl : ∀ j ≤ n, low ≤ x j) (xu : ∀ j ≤ n, x j ≤ 1)
    (zt : ∀ j < n, z j ≤ x j) (bound : ∀ j < n, ClockRace.floor (x j) ≤ z j)
    (off : ∀ j < n, B ≤ z j 0)
    (step : ∀ j < n, x (j+1) = shift h (x j) (z j))
    (init : ClockRace.floor (x 0) 0 ≤ B) :
    spreadPred (x 0) + ClockWait.extra (x 0) * ClockWait.area (x 0 0) B d ≤
      stream h x z n + 4*h := by
  let m := ⌊d/h⌋₊
  have md : (m:ℝ)*h ≤ d := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg dp hp.le))
  have dm : d < (m+1:ℝ)*h := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (d/h))
  have vp : 0 ≤ d-m*h := by linarith
  have vh : d-m*h ≤ h := by linarith
  have l := xl 0 (Nat.zero_le _)
  have u := xu 0 (Nat.zero_le _)
  have e := condorcet_clock_waiting_gain h B hp hs hb x z n (m+1) xl xu zt bound off step init
  have sm := md.trans du
  have a := ClockWait.area_sum hp (by linarith) hb l u init m sm
  rw [fast0] at init
  have b := ClockWait.area_step (l 0) (u 0) hb init (by positivity : (0:ℝ) ≤ m*h) sm
    vp (show d-m*h ≤ 1/10 by linarith)
  rw [show (m:ℝ)*h+(d-m*h)=d by ring] at b
  have t : extra (x 0)*bonus (x 0 0) B (m*h) ≤ ClockWait.gain h B (x 0) m := by
    rw [ClockWait.gain,if_pos sm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (extra_nn l)
  have nn : 0 ≤ ClockWait.gain h B (x 0) m :=
    mul_nonneg (extra_nn l) (le_max_left _ _)
  rw [sum_range_succ] at e
  have sub := mul_le_mul t vh vp nn
  have rem : (d-m*h)^2 ≤ 1/10*h := by
    rw [sq]
    exact mul_le_mul (by linarith) vh vp (by norm_num)
  linarith only [a,e,sub,mul_le_mul_of_nonneg_left b (extra_nn l),hp,
    mul_le_mul_of_nonneg_right sm hp.le,mul_le_mul (extra_le u) rem (sq_nonneg _) zero_le_one]
