import AFTD.Prelude

/-!
# ball_independence_number

Topic: combinatorics   Node: e3059bd5eea8

Provenance: formalization of a published result. Source: arXiv:2612.18532, Section 1

For an explicit dimension d : ℕ and a finite set of centers C : Finset (EuclideanSpace ℝ (Fin d)), ball_independence_number d C is the supremum in ℕ of natural numbers n such that there exists a subset S ⊆ C with cardinality n whose elements have pairwise disjoint closed unit balls: for all distinct x, y ∈ S, Disjoint (Metric.closedBall x 1) (Metric.closedBall y 1).
-/

/-- Maximum cardinality of a pairwise disjoint subfamily of closed unit balls. -/
noncomputable def ball_independence_number (d : ℕ) (C : Finset (EuclideanSpace ℝ (Fin d))) : ℕ :=
  sSup { n : ℕ | ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
    S ⊆ C ∧ S.card = n ∧
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (Metric.closedBall x 1) (Metric.closedBall y 1) }
