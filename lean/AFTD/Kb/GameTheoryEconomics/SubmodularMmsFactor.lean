import AFTD.Prelude

/-!
# submodular_mms_factor

Topic: fair_division   Node: dc797772b6c8

Provenance: formalization of a published result. Source: arXiv:2612.48870 after Theorem 1.2

For an integer k >= 2, the natural approximation factor c_k is 1 - (1 - 1/k)^k.
-/

/-- The submodular maximin share factor c_k = 1 - (1 - 1/k)^k for k agents. -/
noncomputable def submodular_mms_factor (k : ℕ) : ℝ := 1 - (1 - 1 / (k : ℝ)) ^ k
