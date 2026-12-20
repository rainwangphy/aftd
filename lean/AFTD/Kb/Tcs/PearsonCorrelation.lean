import AFTD.Prelude

/-!
# pearson_correlation

Topic: graphs   Node: 7825e195916e

Provenance: formalization of a published result. Source: arXiv:2612.25511 Sec. 2.1, Def. 2.1

The sample Pearson correlation coefficient between two real-valued vectors X and Y indexed by a finite type V is the covariance of X and Y divided by the product of their sample standard deviations (square roots of the sum of squared deviations from the sample mean).
-/

/-- The sample Pearson correlation coefficient between two real-valued vectors on a finite type. -/
noncomputable def pearson_correlation {V : Type*} [Fintype V] (X Y : V → ℝ) : ℝ :=
  let n : ℝ := Fintype.card V
  let meanX := (∑ v : V, X v) / n
  let meanY := (∑ v : V, Y v) / n
  let cov := ∑ v : V, (X v - meanX) * (Y v - meanY)
  let varX := ∑ v : V, (X v - meanX) ^ 2
  let varY := ∑ v : V, (Y v - meanY) ^ 2
  cov / (Real.sqrt varX * Real.sqrt varY)
