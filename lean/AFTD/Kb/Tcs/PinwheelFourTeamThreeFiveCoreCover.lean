import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSevenCoreExtend
import AFTD.Kb.Tcs.PinwheelSevenResidualTwoTeamDensity
import AFTD.Kb.Tcs.PinwheelTwoTeamCoverFromDensity
import AFTD.Kb.Tcs.PinwheelCoverSchedulable

/-!
# pinwheel_four_team_three_five_core_cover

Topic: algorithms   Node: 0caaaddbc354

Provenance: original. Related work: OP-2742; seven-slot core follows arXiv:2612.00099 Section 6.

For every natural c,d,y,z with 6 ≤ c < d, y,z ≥ 1, and real density 1/3 + 3/5 + y/c + z/d at least 139/120, the explicit list of agent periods consisting of [3,5,5,5] followed by y copies of c and z copies of d has a covering schedule.
-/

theorem pinwheel_four_team_three_five_core_cover (c d y z : ℕ) (hc : 6 ≤ c) (hd : c < d) (hy : 1 ≤ y) (hz : 1 ≤ z) (hD : (139 : ℝ)/120 ≤ 1/3 + 3/5 + (y : ℝ)/c + (z : ℝ)/d) : pinwheel_cover_schedulable (Fin.append (![3,5,5,5] : Fin 4 → ℕ) (Fin.append (fun _ : Fin y => c) (fun _ : Fin z => d))) := by
  have h_lin : (9 : ℝ)/40 ≤ (y : ℝ)/c + (z : ℝ)/d := by linarith
  have h_res := pinwheel_seven_residual_two_team_density c d y z hc hd hy hz h_lin
  have hc_pos : 0 < (c + 6) / 7 := by omega
  have hd_pos : 0 < (d + 6) / 7 := by omega
  have h_sched := pinwheel_two_team_cover_from_density ((c + 6) / 7) ((d + 6) / 7) y z hc_pos hd_pos h_res
  have h_eq : (fun i : Fin (y + z) => ((Fin.append (fun _ : Fin y => c) (fun _ : Fin z => d)) i + 6) / 7) =
      Fin.append (fun _ : Fin y => (c + 6) / 7) (fun _ : Fin z => (d + 6) / 7) := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro i; simp
    · intro i; simp
  rw [← h_eq] at h_sched
  exact pinwheel_seven_core_extend (Fin.append (fun _ : Fin y => c) (fun _ : Fin z => d)) h_sched
