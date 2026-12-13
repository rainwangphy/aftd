import AFTD.Prelude

/-!
# is_min_enclosing_ball

Topic: convex_analysis   Node: ae00c3aa4596

Provenance: formalization of a published result. Source: arXiv:2612.12054 Section 2 -- Minimum Enclosing Balls in High Dimensions: Optimal Approximation Across Models

Given a dimension d : ℕ, a finite subset S of the coordinate Euclidean space EuclideanSpace ℝ (Fin d), a center point c : EuclideanSpace ℝ (Fin d), and a real number s : ℝ, `is_min_enclosing_ball S c s` is the proposition that: 0 ≤ s, S is a subset of the closed metric ball Metric.closedBall c s, and for every center v : EuclideanSpace ℝ (Fin d) and radius t : ℝ, if S is a subset of Metric.closedBall v t, then s ≤ t.
-/

/-- Predicate that B(c, s) is the minimum enclosing ball of a finite subset S in EuclideanSpace ℝ (Fin d). -/
def is_min_enclosing_ball {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d)) (s : ℝ) : Prop := 0 ≤ s ∧ (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall c s ∧
  ∀ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ),
    (↑S : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.closedBall v t → s ≤ t
