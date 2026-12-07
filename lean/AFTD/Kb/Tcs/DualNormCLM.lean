import AFTD.Prelude

/-!
# dualNormCLM

Topic: combinatorics   Node: cab4f2cb3c95

Provenance: formalization of a published result. Source: arXiv:2612.04183 Section 2

The dual norm of a continuous linear functional L on a real normed space with respect to an auxiliary norm norm₀ is the supremum of |L(x)| over all vectors x satisfying norm₀(x) ≤ 1.
-/

/-- The dual norm of a continuous linear functional with respect to an auxiliary norm. -/
noncomputable def dualNormCLM {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (norm₀ : V → ℝ) (L : V →L[ℝ] ℝ) : ℝ := sSup { |L x| | (x : V) (_ : norm₀ x ≤ 1) }
