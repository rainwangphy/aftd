import AFTD.Prelude

/-!
# starSearchGeometricBound

Topic: online_algorithms   Node: f1f1845cd02a

Provenance: formalization of a published result. Source: arXiv:2612.17040 Sec. 5, open question 2

For m, k : ℕ, starSearchGeometricBound m k is the closed-form competitive ratio 1 + (2 / 2^k) * inf_{x > 1} (x * ∑_{j=0}^{m-1} x^{j · 2^{k-1}}) / (x - 1) achieved by geometric star search.
-/

/-- The geometric search competitive ratio bound on m rays with k random bits. -/
noncomputable def starSearchGeometricBound (m k : ℕ) : ℝ :=
  1 + (2 / (2^k : ℝ)) * sInf { (x * (∑ j ∈ Finset.range m, x^(j * 2^(k-1)))) / (x - 1) | (x : ℝ) (_ : 1 < x) }
