import AFTD.Prelude
import AFTD.Kb.Tcs.HasTorusApproximationReal
import AFTD.Kb.Tcs.TorusDistance
import AFTD.Kb.Tcs.DegreeSpace

/-!
# hasTorusApproximationReal_zero

Topic: circuits   Node: 8d6a58d5e707

Provenance: helper lemma. arXiv:2611.32163 Theorem 14

For any natural number n and any nonnegative error ε ≥ 0, the zero function (0 : (Fin n → Bool) → ℝ) satisfies HasTorusApproximationReal 0 0 ε.
-/

/-- The zero function has a degree-0 torus approximation with any nonnegative error. -/
theorem hasTorusApproximationReal_zero (n : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    HasTorusApproximationReal (0 : (Fin n → Bool) → ℝ) 0 ε := by
  refine ⟨0, Submodule.zero_mem _, fun x => ?_⟩
  dsimp [torusDistance]
  simp [round_zero, hε]
