import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod

/-!
# pinwheel_four_period_all_folds_below_threshold

Topic: algorithms   Node: 847366a8dc17

Provenance: helper lemma. Folding construction in arXiv:2612.00099, Lemma 5.1; exact checks 48316 and 48317.

The four-team profile (3,1), (5,3), (7,1), (23,2) exceeds 139/120, but folding any one entire team produces residual density strictly below the three-period guarantee 13/12.
-/

theorem pinwheel_four_period_all_folds_below_threshold :
    (139 : ℚ)/120 ≤ 1/3 + 3/5 + 1/7 + 2/23 ∧
    (3 : ℚ)/(pinwheel_team_fold_period 3 1 5) + 1/(pinwheel_team_fold_period 3 1 7) + 2/(pinwheel_team_fold_period 3 1 23) < 13/12 ∧
    (1 : ℚ)/(pinwheel_team_fold_period 5 3 3) + 1/(pinwheel_team_fold_period 5 3 7) + 2/(pinwheel_team_fold_period 5 3 23) < 13/12 ∧
    (1 : ℚ)/(pinwheel_team_fold_period 7 1 3) + 3/(pinwheel_team_fold_period 7 1 5) + 2/(pinwheel_team_fold_period 7 1 23) < 13/12 ∧
    (1 : ℚ)/(pinwheel_team_fold_period 23 2 3) + 3/(pinwheel_team_fold_period 23 2 5) + 1/(pinwheel_team_fold_period 23 2 7) < 13/12 := by  norm_num [pinwheel_team_fold_period]
