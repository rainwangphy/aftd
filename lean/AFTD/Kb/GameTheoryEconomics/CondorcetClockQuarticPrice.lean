import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementChords
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementDistribution
import AFTD.Kb.GameTheoryEconomics.CondorcetClockRetirementMoments
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseArc
import AFTD.Kb.GameTheoryEconomics.CondorcetClockReverseBound
import AFTD.Kb.GameTheoryEconomics.CondorcetClockSharedEchoEndpoints
import AFTD.Kb.GameTheoryEconomics.CondorcetClockPrivateCompression

/-!
# condorcet_clock_quartic_price

Topic: social_choice   Node: ce222e6c9ca2

Provenance: helper lemma. OP-4157, IN-2762. Private drift for one shared input. See state/campaigns/condorcet_four_tools/tangent.md and experiments 78712, 78723, 78792.

A convex quartic with the three indicated nonnegative coefficients of its second derivative has expected value at most p on the normalized retirement law if a mesh of chords and reverse arc estimates gives the offer at p. The mesh can have any finite length.
-/

namespace ClockCurve
open ClockEcho ClockExit ClockPrivate Finset
noncomputable section
set_option maxHeartbeats 5000000

/-- The chord through the endpoints, or a lower bound from the reverse arc. -/
def priced (Z Y t f : ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ (f ≤ t*((1-Y)/Z) ∨
    ((1-t)*Z/(1-Z) ≤ 4 ∧ 1/2 ≤ 1-coeff Y*((1-t)*Z/(1-Z)) ∧
      f*Z+1/1000000000000 ≤ 1-arcTop Y ((1-t)*Z/(1-Z))))

/-- An upper price for the expectation of one convex quartic. -/
def offer (Z Y a b c p : ℝ) : Prop :=
  ∃ (N : ℕ) (z f : ℕ → ℝ), z 0 = 0 ∧ z N = 1 ∧ (∀ j < N, z j ≤ z (j+1)) ∧
    (∀ j ≤ N, priced Z Y (z j) (f j)) ∧
    (1-Y)/Z*qder a b c 1 - ∑ j ∈ range N, piece a b c (z j) (z (j+1)) (f j) (f (j+1)) ≤ p

lemma linpiece (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (n : ℕ) (hn : 0 < n) (s : Stream) (w : ℕ → ℝ) (law : Law h n s w)
    (Y Z : ℝ) (sy : s.a n = Y) (eq : Z = 1-(1-h)^n)
    (yl : 58/100 ≤ Y) (up : ∀ j ≤ n, s.a j ≤ 1)
    (step : ∀ j < n, s.a j-h*cap (1-s.a j) ≤ s.a (j+1))
    (t f : ℝ) (ok : priced Z Y t f) : f ≤ mean n w (fun m => min (ratio h n m) t) := by
  have h1 : h < 1 := by linarith
  obtain ⟨tl,tu,r|⟨v4,v2,r⟩⟩ := ok
  · have m := (condorcet_clock_retirement_moments h hp h1 n hn s w law).1
    rw [sy,← eq] at m
    rw [← m,← mean_smul] at r
    refine r.trans (mean_mono law fun i _ => ?_)
    obtain ⟨l,u,_⟩ := ratio_box hp h1 hn i
    exact le_min (mul_le_of_le_one_left l tu) (mul_le_of_le_one_right tl u)
  · have a := condorcet_clock_retirement_arc h hp hs n hn s w law
      (by rw [sy]; exact yl) up step t tl tu
    dsimp only at a
    rw [sy,← eq,show (1-h)^n = 1-Z by rw [eq]; ring] at a
    have zp : 0 < Z := eq.symm ▸ sub_pos.mpr (pow_lt_one₀ (sub_pos.mpr h1).le
      (show 1-h<1 by linarith) hn.ne')
    refine le_trans ?_ (a v4 v2)
    rw [le_div_iff₀ zp]; linarith

def left (p t : ℝ) := quart 1 (-(2/3)) (1/6) t - p
def middle (p t : ℝ) := quart 0 (2/3) (-(1/3)) t - p
def right (p t : ℝ) := quart 0 0 (1/6) t - p

end
end ClockCurve

open ClockCurve ClockEcho ClockExit ClockPrivate Finset
set_option maxHeartbeats 5000000

theorem condorcet_clock_quartic_price
    (h : ℝ) (hp : 0 < h) (hs : 1000000000000*h ≤ 1)
    (n : ℕ) (hn : 0 < n) (s : Stream) (w : ℕ → ℝ) (law : Law h n s w)
    (Y Z : ℝ) (sy : s.a n = Y) (eq : Z = 1-(1-h)^n)
    (yl : 58/100 ≤ Y) (up : ∀ j ≤ n, s.a j ≤ 1)
    (step : ∀ j < n, s.a j-h*cap (1-s.a j) ≤ s.a (j+1))
    (a b c p : ℝ) (fa : 0 ≤ a) (fb : 0 ≤ a+3*b/2) (fc : 0 ≤ a+3*b+6*c)
    (ok : offer Z Y a b c p) :
    mean n w (fun m => quart a b c (ratio h n m) - p) ≤ 0 := by
  obtain ⟨N,z,f,start,last,inc,pr,u⟩ := ok
  have a0 := condorcet_clock_retirement_chords h hp (by linarith) n hn s w law a b c fa fb fc N z f
    start last (fun i hi => ⟨(pr i hi.le).1,inc i hi,(pr (i+1) hi).2.1⟩)
    (fun i hi => linpiece h hp hs n hn s w law Y Z sy eq yl up step _ _ (pr i hi))
  dsimp only at a0
  rw [sy,← eq] at a0
  rw [mean_minus,const_mean law.mass]
  exact sub_nonpos.mpr (a0.trans u)
