import AFTD.Prelude

/-!
# kissing_number

Topic: combinatorics   Node: 31e9aa2696a7

Provenance: formalization of a published result. Source: arXiv:2612.18532, Section 1

The kissing number in dimension d is the maximum cardinality of a spherical code on the unit sphere in Euclidean d-space with pairwise inner products at most 1/2.
-/

/-- Maximum cardinality of a spherical code with inner products at most 1/2 in Euclidean d-space. -/
noncomputable def kissing_number (d : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ s : Finset (EuclideanSpace ℝ (Fin d)),
    s.card = n ∧
    (∀ x ∈ s, x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
    ∀ x ∈ s, ∀ y ∈ s, x ≠ y → @inner ℝ (EuclideanSpace ℝ (Fin d)) _ x y ≤ (1 / 2 : ℝ) }
