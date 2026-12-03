import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod

/-!
# pinwheel_six_period_non_core_all_folds_below_threshold

Topic: algorithms   Node: b1a9117c8c00

Provenance: helper lemma. Density-fold route for OP-2742 and exact experiment 48466.

The six-period profile with one agent each at periods 2, 3, 5, 7, 34 and two at period 67 meets the six-period target, but each whole-team fold has five distinct periods and density below the five-period target.
-/

theorem pinwheel_six_period_non_core_all_folds_below_threshold :
    (30221 : ℚ)/24480 ≤ 1/2 + 1/3 + 1/5 + 1/7 + 1/34 + 2/67 ∧
    (1 : ℚ)/(pinwheel_team_fold_period 2 1 3) + (1 : ℚ)/(pinwheel_team_fold_period 2 1 5) + (1 : ℚ)/(pinwheel_team_fold_period 2 1 7) + (1 : ℚ)/(pinwheel_team_fold_period 2 1 34) + (2 : ℚ)/(pinwheel_team_fold_period 2 1 67) < 869/720 ∧
    List.Nodup [pinwheel_team_fold_period 2 1 3, pinwheel_team_fold_period 2 1 5, pinwheel_team_fold_period 2 1 7, pinwheel_team_fold_period 2 1 34, pinwheel_team_fold_period 2 1 67] ∧
    (1 : ℚ)/(pinwheel_team_fold_period 3 1 2) + (1 : ℚ)/(pinwheel_team_fold_period 3 1 5) + (1 : ℚ)/(pinwheel_team_fold_period 3 1 7) + (1 : ℚ)/(pinwheel_team_fold_period 3 1 34) + (2 : ℚ)/(pinwheel_team_fold_period 3 1 67) < 869/720 ∧
    List.Nodup [pinwheel_team_fold_period 3 1 2, pinwheel_team_fold_period 3 1 5, pinwheel_team_fold_period 3 1 7, pinwheel_team_fold_period 3 1 34, pinwheel_team_fold_period 3 1 67] ∧
    (1 : ℚ)/(pinwheel_team_fold_period 5 1 2) + (1 : ℚ)/(pinwheel_team_fold_period 5 1 3) + (1 : ℚ)/(pinwheel_team_fold_period 5 1 7) + (1 : ℚ)/(pinwheel_team_fold_period 5 1 34) + (2 : ℚ)/(pinwheel_team_fold_period 5 1 67) < 869/720 ∧
    List.Nodup [pinwheel_team_fold_period 5 1 2, pinwheel_team_fold_period 5 1 3, pinwheel_team_fold_period 5 1 7, pinwheel_team_fold_period 5 1 34, pinwheel_team_fold_period 5 1 67] ∧
    (1 : ℚ)/(pinwheel_team_fold_period 7 1 2) + (1 : ℚ)/(pinwheel_team_fold_period 7 1 3) + (1 : ℚ)/(pinwheel_team_fold_period 7 1 5) + (1 : ℚ)/(pinwheel_team_fold_period 7 1 34) + (2 : ℚ)/(pinwheel_team_fold_period 7 1 67) < 869/720 ∧
    List.Nodup [pinwheel_team_fold_period 7 1 2, pinwheel_team_fold_period 7 1 3, pinwheel_team_fold_period 7 1 5, pinwheel_team_fold_period 7 1 34, pinwheel_team_fold_period 7 1 67] ∧
    (1 : ℚ)/(pinwheel_team_fold_period 34 1 2) + (1 : ℚ)/(pinwheel_team_fold_period 34 1 3) + (1 : ℚ)/(pinwheel_team_fold_period 34 1 5) + (1 : ℚ)/(pinwheel_team_fold_period 34 1 7) + (2 : ℚ)/(pinwheel_team_fold_period 34 1 67) < 869/720 ∧
    List.Nodup [pinwheel_team_fold_period 34 1 2, pinwheel_team_fold_period 34 1 3, pinwheel_team_fold_period 34 1 5, pinwheel_team_fold_period 34 1 7, pinwheel_team_fold_period 34 1 67] ∧
    (1 : ℚ)/(pinwheel_team_fold_period 67 2 2) + (1 : ℚ)/(pinwheel_team_fold_period 67 2 3) + (1 : ℚ)/(pinwheel_team_fold_period 67 2 5) + (1 : ℚ)/(pinwheel_team_fold_period 67 2 7) + (1 : ℚ)/(pinwheel_team_fold_period 67 2 34) < 869/720 ∧
    List.Nodup [pinwheel_team_fold_period 67 2 2, pinwheel_team_fold_period 67 2 3, pinwheel_team_fold_period 67 2 5, pinwheel_team_fold_period 67 2 7, pinwheel_team_fold_period 67 2 34] := by
  norm_num [pinwheel_team_fold_period]
