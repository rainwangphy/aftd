import AFTD.Prelude

/-!
# op_3630_critical_t_pos_and_lt_one

Topic: information   Node: 86d752feed72

Provenance: original. Related work: arXiv:2612.13851

For any real parameters 0 < a < c < 1, the critical stationary parameter t = √(a * (1 - a)) / (√(a * (1 - a)) + √(c * (1 - c))) satisfies 0 < t and t < 1.
-/

/-- The critical stationary parameter t lies strictly between 0 and 1 for any positive binary asymmetric channel. -/
theorem op_3630_critical_t_pos_and_lt_one (a c : ℝ) (ha : 0 < a) (hac : a < c) (hc : c < 1) :
    let t : ℝ := Real.sqrt (a * (1 - a)) / (Real.sqrt (a * (1 - a)) + Real.sqrt (c * (1 - c)))
    0 < t ∧ t < 1 := by
  intro t
  have ha1 : a < 1 := lt_trans hac hc
  have h1a : 0 < 1 - a := by linarith
  have h1c : 0 < 1 - c := by linarith
  have hc0 : 0 < c := lt_trans ha hac
  have ha_prod : 0 < a * (1 - a) := mul_pos ha h1a
  have hc_prod : 0 < c * (1 - c) := mul_pos hc0 h1c
  have hu : 0 < Real.sqrt (a * (1 - a)) := Real.sqrt_pos.mpr ha_prod
  have hv : 0 < Real.sqrt (c * (1 - c)) := Real.sqrt_pos.mpr hc_prod
  have huv : 0 < Real.sqrt (a * (1 - a)) + Real.sqrt (c * (1 - c)) := add_pos hu hv
  refine ⟨div_pos hu huv, ?_⟩
  rw [div_lt_one huv]
  linarith
