import AFTD.Prelude

/-!
# is_cake_profile

Topic: fair_division   Node: f787677d3b47

Provenance: formalization of a published result. Source: Robertson-Webb query model as in A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting, arXiv:2611.30002, and Aziz and Mackenzie, arXiv:1604.03655

Let n be a natural number and let μ assign to every agent i in Fin n a measure μ i on ℝ (a MeasureTheory.Measure ℝ). The property that, for every agent i in Fin n, μ i is a probability measure on ℝ, every single point has μ i measure zero, and the cake, the closed interval [0,1], has μ i measure one.
-/

def is_cake_profile {n : ℕ} (μ : Fin n → MeasureTheory.Measure ℝ) : Prop :=
  ∀ i, MeasureTheory.IsProbabilityMeasure (μ i) ∧ MeasureTheory.NullSingletonClass (μ i) ∧ μ i (Set.Icc 0 1) = 1
