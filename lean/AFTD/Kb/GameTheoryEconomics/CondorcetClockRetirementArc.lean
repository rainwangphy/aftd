import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_retirement_arc

Topic: social_choice   Node: b9c0d3e4f92e

Provenance: helper lemma. OP-4157, IN-2737. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_moving.md, experiment 77871.

At an arbitrary real cut of the normalized retirement time, the expected minimum with the cut has a lower estimate from the rational reverse arc, with an allowance of one tick divided by geometric horizon. The cut need not be a tick.
-/

namespace ClockExit
open ClockEcho ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

lemma arc_mono {y v z : ℝ} (yl : 58/100 ≤ y) (yh : y ≤ 1)
    (vl : 0 ≤ v) (vz : v ≤ z) (hz : 1/2 ≤ 1-coeff y*z) :
    arcTop y v ≤ arcTop y z := by
  obtain ⟨cp,_,up⟩ := coeff_limits yl yh
  have hv : 1/2 ≤ 1-coeff y*v := hz.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left vz cp) _)
  have zl := vl.trans vz
  unfold arcTop
  apply add_le_add_right
  apply (div_le_div_iff₀ (pivot_pos vl hv) (pivot_pos zl hz)).mpr
  have weight : 0 ≤ arcWeight z v := by
    unfold arcWeight bow
    linarith only [zl,vl,mul_nonneg zl vl]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg (mul_nonneg (show 0 ≤ epsScale by norm_num [epsScale]) up)
      (sub_nonneg.mpr vz)) weight using 1
  unfold arcWeight pivotDen
  ring

lemma atom_min {n j : ℕ} (jn : j ≤ n) {h : ℝ} (hp : 0 < h) (hs : h < 1) (m : ℕ) :
    min (stamp h n m) (1-(1-h)^j) = 1-(atom h m).a j := by
  have base := (sub_pos.mpr hs).le
  have hi : 1-h ≤ 1 := by linarith
  by_cases mj : m ≤ j
  · have a : (1-h)^j ≤ (1-h)^m := pow_le_pow_of_le_one base hi mj
    simp only [stamp,atom,min_eq_right (mj.trans jn),min_eq_right mj,
      min_eq_left (sub_le_sub_left a 1)]
  · have jm := (lt_of_not_ge mj).le
    have a : (1-h)^(min n m) ≤ (1-h)^j := pow_le_pow_of_le_one base hi (le_min jn jm)
    simp only [stamp,atom,min_eq_left jm,min_eq_right (sub_le_sub_left a 1)]

lemma tick_ceil {n : ℕ} {h r : ℝ} (hp : 0 < h) (hs : h < 1) (rl : 0 ≤ r)
    (ru : r ≤ 1-(1-h)^n) :
    ∃ j ≤ n, r ≤ 1-(1-h)^j ∧ 1-(1-h)^j ≤ r+h := by
  induction n with
  | zero => exact ⟨0,le_rfl,ru,by simp; linarith⟩
  | succ n ih =>
    rcases le_total r (1-(1-h)^n) with hr|hr
    · obtain ⟨j,a,b,c⟩ := ih hr
      exact ⟨j,Nat.le.step a,b,c⟩
    · have up : (1-h)^n ≤ 1 := pow_le_one₀ (sub_pos.mpr hs).le (by linarith)
      refine ⟨n+1,le_rfl,ru,?_⟩
      rw [pow_succ]
      linarith only [hr,mul_le_mul_of_nonneg_left up hp.le]

end
end ClockExit

open ClockExit ClockPrivate ClockEcho Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_retirement_arc
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (s : Stream) (w : ℕ → ℝ) (p : Law h n s w)
    (yl : 58/100 ≤ s.a n) (up : ∀ j ≤ n, s.a j ≤ 1)
    (step : ∀ j < n, s.a j - h*cap (1-s.a j) ≤ s.a (j+1))
    (t : ℝ) (tl : 0 ≤ t) (tu : t ≤ 1) :
    let Z := 1-(1-h)^n
    let v := (1-t)*Z/(1-h)^n
    v ≤ 4 → 1/2 ≤ 1-coeff (s.a n)*v →
    (1-arcTop (s.a n) v-h)/Z ≤ mean n w (fun m => min (ClockExit.ratio h n m) t) := by
  intro Z v vu hv
  have h1 : h < 1 := by linarith
  have base := sub_pos.mpr h1
  have hi : 1-h < 1 := by linarith
  have zp : 0 < Z := sub_pos.mpr (pow_lt_one₀ base.le hi hn.ne')
  have rp : 0 < (1-h)^n := pow_pos base n
  obtain ⟨j,jn,ta,tb⟩ := tick_ceil hp h1 (mul_nonneg tl zp.le) (show t*Z ≤ 1-(1-h)^n from
    (mul_le_mul_of_nonneg_right tu zp.le).trans_eq (one_mul _))
  let z := ((1-h)^j-(1-h)^n)/(1-h)^n
  have zl : 0 ≤ z := div_nonneg (sub_nonneg.mpr (pow_le_pow_of_le_one base.le hi.le jn)) rp.le
  have zv : z ≤ v := by
    apply div_le_div_of_nonneg_right _ rp.le
    unfold Z at *
    linarith only [ta]
  have hz : 1/2 ≤ 1-coeff (s.a n)*z :=
    hv.trans (sub_le_sub_left (mul_le_mul_of_nonneg_left zv (coeff_limits yl (up n le_rfl)).1) _)
  have time : (1+z)*(1-h)^n = (1-h)^j := by
    rw [add_mul,one_mul,show z*(1-h)^n = _ from div_mul_cancel₀ _ rp.ne']
    ring
  have bound := (condorcet_clock_reverse_arc h n s.a hp hs yl up step j jn z zl (zv.trans vu)
    hz time).trans (arc_mono yl (up n le_rfl) zl zv hv)
  have point (m : ℕ) (_ : m < n+2) :
      1 - (atom h m).a j - h ≤ Z * min (ClockExit.ratio h n m) t := by
    rw [← atom_min jn hp h1, mul_min_of_nonneg _ _ zp.le, ClockExit.ratio]
    rw [show Z*(stamp h n m/(1-(1-h)^n)) = stamp h n m by
      exact mul_div_cancel₀ _ zp.ne']
    exact le_min (by linarith only [min_le_left (stamp h n m) (1-(1-h)^j),hp])
      (by linarith only [min_le_right (stamp h n m) (1-(1-h)^j),tb])
  have a := mean_mono p point
  rw [mean_minus,mean_minus,const_mean p.mass,p.surv j jn,const_mean p.mass,mean_smul] at a
  exact (div_le_iff₀' zp).mpr (by linarith only [bound,a])
