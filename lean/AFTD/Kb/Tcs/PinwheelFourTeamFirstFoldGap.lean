import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelFoldGapCutoff
import AFTD.Kb.Tcs.PinwheelLargeSecondPeriodFirstFold
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod

/-!
# pinwheel_four_team_first_fold_gap

Topic: algorithms   Node: 3501188e8fdd

Provenance: helper lemma. Density-fold route for OP-2742 and exact experiment 48466.

For four positive-period teams, a target density of at least 139/120 together with failure of the first-team density fold implies the displayed strict rounding-gap inequality.
-/

theorem pinwheel_four_team_first_fold_gap
    (a b c d x y z w : ℕ)
    (ha : 0 < a) (hx : x < a) (hb : 0 < b) (hc : b < c) (hcd : c ≤ d)
    (hD : (139 : ℝ)/120 ≤ (x : ℝ)/a + (y : ℝ)/b + (z : ℝ)/c + (w : ℝ)/d)
    (hfail : (y : ℝ)/(pinwheel_team_fold_period a x b) +
      (z : ℝ)/(pinwheel_team_fold_period a x c) +
      (w : ℝ)/(pinwheel_team_fold_period a x d) < 13/12) :
    (c : ℝ) * (139/120 - (x : ℝ)/a - (y : ℝ)/b -
      (1 - (x : ℝ)/a) * (13/12 - (y : ℝ)/(pinwheel_team_fold_period a x b))) <
      13/12 - (y : ℝ)/(pinwheel_team_fold_period a x b) := by
  have hcpos : 0 < c := by omega
  have hcR : (0 : ℝ) < c := by exact_mod_cast hcpos
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hxR : (x : ℝ) < a := by exact_mod_cast hx
  have hA : (x : ℝ)/a < 1 := (div_lt_one haR).2 hxR
  have hτ : 0 < (1 : ℝ) - (x : ℝ)/a + 1/c := by
    have hcInv : (0 : ℝ) < 1/c := by positivity
    linarith
  have hz := PinwheelFirstFold.weighted (v:=z) ha hx hcpos (le_refl c)
  have hw := PinwheelFirstFold.weighted (v:=w) ha hx hcpos hcd
  change (z : ℝ)/c ≤ ((1-(x : ℝ)/a)+1/c) * ((z : ℝ)/(pinwheel_team_fold_period a x c)) at hz
  change (w : ℝ)/d ≤ ((1-(x : ℝ)/a)+1/c) * ((w : ℝ)/(pinwheel_team_fold_period a x d)) at hw
  apply pinwheel_fold_gap_cutoff (139/120) (13/12) ((x : ℝ)/a) ((y : ℝ)/b) (1-(x : ℝ)/a)
    ((y : ℝ)/(pinwheel_team_fold_period a x b)) c
    ((z : ℝ)/c + (w : ℝ)/d)
    ((z : ℝ)/(pinwheel_team_fold_period a x c) + (w : ℝ)/(pinwheel_team_fold_period a x d)) hcR hτ
  · linarith
  · nlinarith
  · linarith
