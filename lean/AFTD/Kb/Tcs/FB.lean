import AFTD.Prelude
import AFTD.Kb.Tcs.BallIndependenceNumber

/-!
# f_B

Topic: combinatorics   Node: 9fae5adf37ed

Provenance: formalization of a published result. Source: arXiv:2612.18532, Section 1

For dimension d : ℕ, the covering constant f_B d for closed unit balls in EuclideanSpace ℝ (Fin d) is the infimum over all nonempty finite sets of centers C of the ratio ((ball_independence_number d C : ℝ) * MeasureTheory.volume.real (Metric.closedBall 0 1)) / MeasureTheory.volume.real (⋃ x ∈ C, Metric.closedBall x 1).
-/

/-- Covering constant for closed unit balls in Euclidean d-space. -/
noncomputable def f_B (d : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ C : Finset (EuclideanSpace ℝ (Fin d)), C.Nonempty ∧
    r = ((ball_independence_number d C : ℝ) * MeasureTheory.volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) /
      MeasureTheory.volume.real (⋃ x ∈ C, Metric.closedBall x 1) }
