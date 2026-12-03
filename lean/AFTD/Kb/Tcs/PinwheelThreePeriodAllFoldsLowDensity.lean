import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod

/-!
# pinwheel_three_period_all_folds_low_density

Topic: algorithms   Node: 858240d6b5d2

Provenance: helper lemma. Folding construction in arXiv:2612.00099, Lemma 5.1; exact checks 48316 and 48317.

The three-team profile (3,1), (5,3), (38,6) exceeds the three-period target 13/12, but folding any one entire team produces residual density strictly below one.
-/

theorem pinwheel_three_period_all_folds_low_density :
    (13 : ℚ) / 12 ≤ 1/3 + 3/5 + 6/38 ∧
    (3 : ℚ)/(pinwheel_team_fold_period 3 1 5) + 6/(pinwheel_team_fold_period 3 1 38) < 1 ∧
    (1 : ℚ)/(pinwheel_team_fold_period 5 3 3) + 6/(pinwheel_team_fold_period 5 3 38) < 1 ∧
    (1 : ℚ)/(pinwheel_team_fold_period 38 6 3) + 3/(pinwheel_team_fold_period 38 6 5) < 1 := by  norm_num [pinwheel_team_fold_period]
