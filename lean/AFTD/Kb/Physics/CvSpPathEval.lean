import AFTD.Prelude
import AFTD.Kb.Physics.SpPath
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_sp_path_eval

Topic: quantum_mechanics   Node: 50b0dc4f4beb

Provenance: helper lemma. folklore

For any natural number j ≥ 1, the continuous-variable evaluation of the path of j elementary links sp_path j at parameter t is t^j.
-/

/-- The continuous-variable evaluation of a path of j elementary links at parameter t is t^j. -/
theorem cv_sp_path_eval (j : ℕ) (hj : 1 ≤ j) (t : ℝ) :
    cv_eval (sp_path j) t = t ^ j := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [sp_path.eq_2, cv_eval.eq_1, pow_one]
  | succ m hm ih =>
    have hm0 : m ≠ 0 := by omega
    rw [sp_path.eq_3 m hm0, cv_eval.eq_2, ih, cv_eval.eq_1, pow_succ]
