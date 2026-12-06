import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSpInverseWindowInput
import AFTD.Kb.Physics.CvSpInverseWindowOrbitDynamics
import AFTD.Kb.Physics.CvSpSidedQuadraticRemainder
import AFTD.Kb.PositiveSidedInverseOrbitScaling
import AFTD.Kb.Physics.CvSpEvalStrictMonoOnUnit

/-!
# cv_sp_inverse_window_scaling_limit

Topic: quantum_mechanics   Node: 2a81196e01f9

Provenance: helper lemma. step towards cv_sp_critical_window_asymmetry

For any tree H with an interior fixed point r having one-sided derivatives 1 < L <= R and no other fixed points in (0,1), the iterated inverse window inputs cv_sp_inverse_window_input H n y satisfy geometric convergence to a strictly positive constant C > 0 for all y in (0,1) distinct from r.
-/

/-- Geometric convergence of inverse window inputs to a strictly positive constant C > 0. -/
theorem cv_sp_inverse_window_scaling_limit (H : SeriesParallelTree) (r L R : ℝ)
    (hr : r ∈ Set.Ioo 0 1) (hfix : cv_eval H r = r) (hL : 1 < L) (hLR : L ≤ R)
    (hderL : HasDerivWithinAt (cv_eval H) L (Set.Iic r) r)
    (hderR : HasDerivWithinAt (cv_eval H) R (Set.Ici r) r)
    (hless : ∀ t : ℝ, 0 < t → t < r → cv_eval H t < t)
    (hmore : ∀ t : ℝ, r < t → t < 1 → t < cv_eval H t) :
    ∀ y ∈ Set.Ioo 0 1, y ≠ r →
      ∃ C : ℝ, 0 < C ∧
        Filter.Tendsto (fun n => (if y < r then L else R) ^ n * |cv_sp_inverse_window_input H n y - r|)
          Filter.atTop (nhds C) := by
  obtain ⟨l, u, B, hB, hl, hu, hleft, hright⟩ := cv_sp_sided_quadratic_remainder H r hr
  have el : l = L := (hl.derivWithin (uniqueDiffWithinAt_Iic r)).symm.trans
    (hderL.derivWithin (uniqueDiffWithinAt_Iic r))
  have eu : u = R := (hu.derivWithin (uniqueDiffWithinAt_Ici r)).symm.trans
    (hderR.derivWithin (uniqueDiffWithinAt_Ici r))
  subst l
  subst u
  intro y hy hne
  let z := fun n => cv_sp_inverse_window_input H n y
  obtain ⟨hzero, hstep, hlim⟩ := cv_sp_inverse_window_orbit_dynamics H r y hr hy hfix hless hmore
  have rec' (n : ℕ) : cv_eval H (z (n+1)) = z n := (hstep n).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have side (n : ℕ) : z n < r := by
      induction n with
      | zero => exact hzero.trans_lt hlt
      | succ n ih => exact (cv_sp_inverse_window_orbit_dynamics_step_lt H r hfix hless hmore
          (z n) (z (n+1)) (hstep (n+1)).1 (rec' n) ih).1
    simp only [if_pos hlt]
    exact positive_sided_inverse_orbit_scaling (cv_eval H) r L B (-1) (Set.Iic r)
      hL hB (Or.inr rfl) hfix z (fun n => by linarith [side n])
      (fun n => (side n).le) hlim rec' hleft
  · have side (n : ℕ) : r < z n := by
      induction n with
      | zero => exact hgt.trans_eq hzero.symm
      | succ n ih => exact (cv_sp_inverse_window_orbit_dynamics_step_gt H r hfix hless hmore
          (z n) (z (n+1)) (hstep (n+1)).1 (rec' n) ih).1
    simp only [if_neg hgt.not_gt]
    exact positive_sided_inverse_orbit_scaling (cv_eval H) r R B 1 (Set.Ici r)
      (hL.trans_le hLR) hB (Or.inl rfl) hfix z (fun n => by linarith [side n])
      (fun n => (side n).le) hlim rec' hright
