import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementChords
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints

/-!
# condorcet_clock_retirement_knots

Topic: social_choice   Node: 28c53d7c93dc

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2737, existing retirement argument for condorcet_clock_private_drift in CD2737BTransfer.lean. See state/campaigns/condorcet_four_tools/clock_duration.md and clock_tail.md. This is conditional on the stated hypotheses and supplies no coverage data.

Under the retirement law and the survival and speed bounds, a certified grid centers the normalized first moment exactly and gives upper bounds on the three specified convex quartic moments.
-/

namespace ClockOffer
open Finset ClockExit ClockPrivate
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000

def admissible (Z Y t f : ℝ) :=
  let v := (1-t)*Z/(1-Z)
  0 ≤ t ∧ t ≤ 1 ∧ (f ≤ (1-Y)/Z*t ∨
    (v ≤ 4 ∧ 1/2 ≤ 1-ClockEcho.coeff Y*v ∧ f ≤ (1-ClockEcho.arcTop Y v-1/1000000000000)/Z))

structure Grid (Z Y : ℝ) where
  size : ℕ
  cut : ℕ → ℝ
  value : ℕ → ℝ
  first : cut 0 = 0
  last : cut size = 1
  ordered : ∀ j < size, cut j ≤ cut (j+1)
  check : ∀ j ≤ size, admissible Z Y (cut j) (value j)

variable {h : ℝ} {n : ℕ} {s : Stream} {w : ℕ → ℝ}

lemma cut_lower (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (hn : 0 < n)
    (p : Law h n s w) (yl : 58/100 ≤ s.a n) (up : ∀ j ≤ n, s.a j ≤ 1)
    (step : ∀ j < n, s.a j - h*ClockEcho.cap (1-s.a j) ≤ s.a (j+1))
    (t f : ℝ) (test : admissible (1-(1-h)^n) (s.a n) t f) :
    f ≤ mean n w (fun m => min (ratio h n m) t) := by
  have h1 : h < 1 := by linarith
  have zp : 0 < 1-(1-h)^n := sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr h1).le
    (show 1-h < 1 by linarith) hn.ne')
  obtain ⟨tl,tu,lo|⟨vu,hv,fa⟩⟩ := test
  · have m := (condorcet_clock_retirement_moments h hp h1 n hn s w p).1
    apply lo.trans
    rw [← m,mul_comm,← mean_smul]
    apply mean_mono p
    intro i _
    have v := ratio_box hp h1 hn i
    exact le_min (mul_le_of_le_one_left v.1 tu) (mul_le_of_le_one_right tl v.2.1)
  · rw [sub_sub_cancel] at vu hv fa
    refine fa.trans (le_trans ?_
      (condorcet_clock_retirement_arc h hp hs n hn s w p yl up step t tl tu vu hv))
    exact div_le_div_of_nonneg_right (sub_le_sub_left (by linarith only [hs]) _) zp.le

def major {Z Y : ℝ} (g : Grid Z Y) (a b c : ℝ) :=
  (1-Y)/Z*qder a b c 1 -
    ∑ j ∈ range g.size, piece a b c (g.cut j) (g.cut (j+1)) (g.value j) (g.value (j+1))

def q0 (t : ℝ) := quart 1 (-2/3) (1/6) t
def q1 (t : ℝ) := quart 0 (2/3) (-1/3) t
def q2 (t : ℝ) := quart 0 0 (1/6) t

structure Shifts where
  m : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

def shift {Z Y : ℝ} (g : Grid Z Y) : Shifts :=
  ⟨(1-Y)/Z, major g 1 (-2/3) (1/6), major g 0 (2/3) (-1/3), major g 0 0 (1/6)⟩

end
end ClockOffer

open ClockOffer ClockExit ClockPrivate Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_retirement_knots
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1) (n : ℕ) (hn : 0 < n)
    (s : Stream) (w : ℕ → ℝ) (p : Law h n s w)
    (yl : 58/100 ≤ s.a n) (up : ∀ j ≤ n, s.a j ≤ 1)
    (step : ∀ j < n, s.a j - h*ClockEcho.cap (1-s.a j) ≤ s.a (j+1))
    (g : Grid (1-(1-h)^n) (s.a n)) :
    let r := shift g
    mean n w (fun m => ratio h n m-r.m) = 0 ∧
    mean n w (fun m => q0 (ratio h n m)-r.a) ≤ 0 ∧
    mean n w (fun m => q1 (ratio h n m)-r.b) ≤ 0 ∧
    mean n w (fun m => q2 (ratio h n m)-r.c) ≤ 0 := by
  intro r
  have h1 : h < 1 := by linarith
  have gap := fun j hj => cut_lower hp hs hn p yl up step _ _ (g.check j hj)
  have bound (a b c : ℝ) (u : 0 ≤ a) (v : 0 ≤ a+3*b/2) (t : 0 ≤ a+3*b+6*c) :
      mean n w (fun m => quart a b c (ratio h n m)) ≤ major g a b c := by
    apply condorcet_clock_retirement_chords h hp h1 n hn s w p a b c u v t g.size g.cut g.value
      g.first g.last _ gap
    exact fun j hj => ⟨(g.check j hj.le).1,g.ordered j hj,(g.check _ hj).2.1⟩
  simp only [mean_minus,const_mean p.mass,r,shift,q0,q1,q2,sub_nonpos,
    (condorcet_clock_retirement_moments h hp h1 n hn s w p).1,sub_self,true_and]
  exact ⟨bound _ _ _ (by norm_num) (by norm_num) (by norm_num),
    bound _ _ _ (by norm_num) (by norm_num) (by norm_num),
    bound _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩
