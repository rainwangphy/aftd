import AFTD.Prelude

/-!
# tensor_bsc_critical_threshold

Topic: information   Node: 75cdfa015123

Provenance: formalization of a published result. Source: arXiv:2612.13851

For parameters a and d, the fourth-order critical threshold is d / (3 * a * (1 - a) - d).
-/

/-- Fourth-order critical threshold d / (3a(1 - a) - d). -/
noncomputable def tensor_bsc_critical_threshold (a d : ℝ) : ℝ :=
  d / (3 * a * (1 - a) - d)
