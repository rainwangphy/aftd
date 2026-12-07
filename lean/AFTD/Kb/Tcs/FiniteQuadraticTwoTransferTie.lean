import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteQuadraticTwoTransferIdentity

/-!
# finite_quadratic_two_transfer_tie

Topic: graphs   Node: 15614a098b8f

Provenance: helper lemma.

At a maximum of a finite quadratic form, opposite positive transfers in a zero-quadratic direction both preserve the value.
-/

theorem finite_quadratic_two_transfer_tie
    {ι : Type*} [Fintype ι] (C : ι → ι → ℝ) (x d : ι → ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hzero : (∑ i, ∑ j, C i j * d i * d j) = 0)
    (hup : (∑ i, ∑ j, C i j * (x i + b*d i) * (x j + b*d j)) ≤
      (∑ i, ∑ j, C i j * x i * x j))
    (hdown : (∑ i, ∑ j, C i j * (x i - a*d i) * (x j - a*d j)) ≤
      (∑ i, ∑ j, C i j * x i * x j)) :
    (∑ i, ∑ j, C i j * (x i + b*d i) * (x j + b*d j)) =
      (∑ i, ∑ j, C i j * x i * x j) ∧
    (∑ i, ∑ j, C i j * (x i - a*d i) * (x j - a*d j)) =
      (∑ i, ∑ j, C i j * x i * x j) := by
  have h := finite_quadratic_two_transfer_identity C x d a b
  rw [hzero, mul_zero, add_zero] at h
  constructor <;> nlinarith
