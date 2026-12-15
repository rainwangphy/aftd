import AFTD.Prelude

/-!
# op_3630_symmetric_channel_satisfies_sixth_order_condition

Topic: information   Node: 5e654d0bd246

Provenance: original. Related work: knowledgebase; arXiv:2612.13851 Theorem 3(c)

For any real parameter 0 < a < 1/2 and c = 1 - a, setting D = (√(c * (1 - a)) - √(a * (1 - c)))^2 and t = √(a * (1 - a)) / (√(a * (1 - a)) + √(c * (1 - c))), the sixth-order condition 17 ≤ (74 + 6 * D) * t * (1 - t) holds.
-/

/-- For any binary symmetric channel, the sixth-order boundary condition holds. -/
theorem op_3630_symmetric_channel_satisfies_sixth_order_condition
    (a : ℝ) (ha : 0 < a) (ha2 : a < 1 / 2) :
    let c : ℝ := 1 - a
    let D : ℝ := (Real.sqrt (c * (1 - a)) - Real.sqrt (a * (1 - c))) ^ 2
    let t : ℝ := Real.sqrt (a * (1 - a)) / (Real.sqrt (a * (1 - a)) + Real.sqrt (c * (1 - c)))
    17 ≤ (74 + 6 * D) * t * (1 - t) := by
  intro c D t
  have h_pos : 0 < a * (1 - a) := by
    have : 0 < 1 - a := by linarith
    positivity
  have h_sqrt_ne : Real.sqrt (a * (1 - a)) ≠ 0 := by
    have : 0 < Real.sqrt (a * (1 - a)) := Real.sqrt_pos.mpr h_pos
    linarith
  have ht : t = 1 / 2 := by
    change Real.sqrt (a * (1 - a)) / (Real.sqrt (a * (1 - a)) + Real.sqrt (c * (1 - c))) = 1 / 2
    have hc : c * (1 - c) = a * (1 - a) := by
      change (1 - a) * (1 - (1 - a)) = a * (1 - a)
      ring
    rw [hc]
    have hsum : Real.sqrt (a * (1 - a)) + Real.sqrt (a * (1 - a)) = 2 * Real.sqrt (a * (1 - a)) := by ring
    rw [hsum]
    have hdiv : Real.sqrt (a * (1 - a)) / (2 * Real.sqrt (a * (1 - a))) = (1 / 2) * (Real.sqrt (a * (1 - a)) / Real.sqrt (a * (1 - a))) := by ring
    rw [hdiv, div_self h_sqrt_ne, mul_one]
  have hD : 0 ≤ D := by
    dsimp [D]
    exact sq_nonneg _
  rw [ht]
  nlinarith
