import AFTD.Prelude
import AFTD.Kb.Physics.CvParallel

/-!
# cv_diamond_quality_threshold

Topic: quantum_mechanics   Node: 683f1ea592e9

Provenance: original. Related work: arXiv:2612.01750

Given a real leakage parameter t, with p = (Real.sqrt 5 - 1) / 2, cv_diamond_quality_threshold t is the supremum of {0} ∪ {e : ℝ | 0 ≤ e ∧ e ≤ 1 - t ∧ ∃ n : ℕ, (17 : ℝ) / 20 < ∫ x, x ∂(iterate e n)}, where for e ∈ ℝ, iterate e is the sequence of measures on ℝ defined recursively by: at n = 0, iterate e 0 = ENNReal.ofReal p • MeasureTheory.Measure.dirac (1 - e) + ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac t; at n + 1, iterate e (n + 1) is the pushforward under (fun v : Fin 4 → ℝ => cv_parallel (v 0 * v 1) (v 2 * v 3)) of the 4-fold product measure MeasureTheory.Measure.pi (fun _ => iterate e n). The expectation is the first moment ∫ x, x ∂(iterate e n) of the random variable exceeding 17/20.
-/

/-- Critical quality defect threshold for continuous-variable diamond recurrence with leakage t. -/
noncomputable def cv_diamond_quality_threshold (t : ℝ) : ℝ :=
  let p : ℝ := (Real.sqrt 5 - 1) / 2
  let rec iterate (e : ℝ) : ℕ → MeasureTheory.Measure ℝ
    | 0 => ENNReal.ofReal p • MeasureTheory.Measure.dirac (1 - e) +
           ENNReal.ofReal (1 - p) • MeasureTheory.Measure.dirac t
    | n + 1 => MeasureTheory.Measure.map
        (fun v : Fin 4 → ℝ => cv_parallel (v 0 * v 1) (v 2 * v 3))
        (MeasureTheory.Measure.pi fun _ => iterate e n)
  sSup ({0} ∪ {e : ℝ | 0 ≤ e ∧ e ≤ 1 - t ∧ ∃ n : ℕ, (17 : ℝ) / 20 < ∫ x, x ∂(iterate e n)})
