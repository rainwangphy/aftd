import AFTD.Prelude

/-!
# erased_bsc_supercritical_threshold_iff

Topic: information   Node: b2b6ff0c25a4

Provenance: helper lemma. arXiv:2612.13851

For real parameters 0 < h < 1, 0 < r < 1, and p > 1, the supercritical condition (1 - r^2) / (2 * (1 - r^2) + 3 * (1 - h) * r^2) < p * (p - 1) is equivalent to 2 * (3 - (2 * p - 1)^2) * (1 - r^2) < 3 * (1 - h) * ((2 * p - 1)^2 - 1) * r^2.
-/

/-- The supercritical order condition is equivalent to the strict reversal of the critical threshold inequality. -/
theorem erased_bsc_supercritical_threshold_iff (h r p : ℝ)
    (hh : 0 < h) (h1 : h < 1) (hr : 0 < r) (hr1 : r < 1) (hp : 1 < p) :
    (1 - r ^ 2) / (2 * (1 - r ^ 2) + 3 * (1 - h) * r ^ 2) < p * (p - 1) ↔
      2 * (3 - (2 * p - 1) ^ 2) * (1 - r ^ 2) < 3 * (1 - h) * ((2 * p - 1) ^ 2 - 1) * r ^ 2 := by
  have hr2_lt : r ^ 2 < 1 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have h1r2 : 0 < 1 - r ^ 2 := by linarith
  have h1h : 0 < 1 - h := by linarith
  have hr2pos : 0 < r ^ 2 := by positivity
  have hD : 0 < 2 * (1 - r ^ 2) + 3 * (1 - h) * r ^ 2 := by
    have hA : 0 < 2 * (1 - r ^ 2) := by positivity
    have hB : 0 < 3 * (1 - h) * r ^ 2 := by positivity
    linarith
  rw [div_lt_iff₀ hD]
  ring_nf
  constructor <;> intro H <;> linarith
