import AFTD.Prelude

/-!
# finite_quadratic_two_transfer_identity

Topic: graphs   Node: f6c50968ec17

Provenance: helper lemma.

For any finite quadratic form, a weighted average of the two opposite transfers equals the original form plus the transfer-direction quadratic correction.
-/

theorem finite_quadratic_two_transfer_identity
    {ι : Type*} [Fintype ι] (C : ι → ι → ℝ) (x d : ι → ℝ) (a b : ℝ) :
    a * (∑ i, ∑ j, C i j * (x i + b*d i) * (x j + b*d j)) +
      b * (∑ i, ∑ j, C i j * (x i - a*d i) * (x j - a*d j)) =
    (a+b) * (∑ i, ∑ j, C i j * x i * x j) +
      a*b*(a+b) * (∑ i, ∑ j, C i j * d i * d j) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring
