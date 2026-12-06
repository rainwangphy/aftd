import AFTD.Prelude
import AFTD.Kb.Physics.SpPath
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvParallel
import AFTD.Kb.Physics.CvSpPathEval
import AFTD.Kb.Physics.SeriesParallelTree

/-!
# cv_sp_parallel_path_eval

Topic: quantum_mechanics   Node: df7389c1281b

Provenance: helper lemma. folklore

For any natural numbers k ≥ 1 and l ≥ 1, the continuous-variable evaluation of the parallel composition of paths of lengths k and l, (sp_path k).parallel (sp_path l), at parameter t equals cv_parallel (t^k) (t^l).
-/

/-- The continuous-variable evaluation of two parallel paths of lengths k and l is cv_parallel (t^k) (t^l). -/
theorem cv_sp_parallel_path_eval (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) (t : ℝ) :
    cv_eval ((sp_path k).parallel (sp_path l)) t = cv_parallel (t ^ k) (t ^ l) := by
  simp [cv_eval, cv_sp_path_eval k hk t, cv_sp_path_eval l hl t]
