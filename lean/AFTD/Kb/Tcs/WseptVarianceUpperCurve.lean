import AFTD.Prelude

/-!
# wsept_variance_upper_curve

Topic: approximation   Node: fa9a4f2fbcc6

Provenance: formalization of a published result. Source: von Aspern, Schulz and Vairo, arXiv:2611.30731 (2026), Theorem 3 and equations (8)–(9). https://arxiv.org/html/2611.30731v1 The Bernoulli formulas specialize the expectation to independent two-point processing times.

For real δ at most one the function takes value 1+(1+δ)/(2+sqrt(8(1+δ))). For δ greater than one it takes value 1+(1+δ)/(3+sqrt(7+2δ)). At nonnegative δ this is the published WSEPT upper bound in terms of the squared coefficient of variation.
-/

noncomputable def wsept_variance_upper_curve (δ : ℝ) : ℝ :=
  if δ ≤ 1 then 1 + (1+δ)/(2+Real.sqrt (8*(1+δ)))
  else 1 + (1+δ)/(3+Real.sqrt (7+2*δ))
