import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotPrefixCheck
import AFTD.Kb.Tcs.PinwheelSixTeamUnknownPivotChecksSevenThroughNine

/-!
# pinwheel_six_team_unknown_pivot_checks_all_large_minima

Topic: algorithms   Node: 8fac3a3bdee6

Provenance: helper lemma. Prospective-pivot proof for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 49266, 49271 and 49291.

The six-team prospective-pivot check passes for all 38 remaining first periods, from seven through forty-four.
-/

theorem pinwheel_six_team_unknown_pivot_checks_all_large_minima : ∀ z : ℕ, 7 ≤ z → z < 45 → pinwheel_six_team_unknown_pivot_prefix_check z=true := by
  intro z lo hi
  by_cases h : z<10
  · exact pinwheel_six_team_unknown_pivot_checks_seven_through_nine z lo h
  have accepted : (List.range 35).all (fun j=>pinwheel_six_team_unknown_pivot_prefix_check (10+j))=true := by
    set_option maxRecDepth 18000 in
    set_option maxHeartbeats 32000000 in
    decide +kernel
  have v := List.all_eq_true.mp accepted (z-10) (List.mem_range.mpr (by omega : z-10<35))
  simpa only [show 10+(z-10)=z by omega] using v
