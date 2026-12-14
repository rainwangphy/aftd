import AFTD.Prelude

/-!
# wsept_staircase_ratio

Topic: approximation   Node: 48b1299f8fa3

Provenance: original. Related work: arXiv:2611.30731

For a real number q, wsept_staircase_ratio q is defined as 1 + 1 / (2 * q * L), where L is the infimum over all natural numbers k ≥ 2 of the staircase levels L_k = a + Real.sqrt (a^2 + k + 1/k + 1/q) with a = (1 + 1/k) / 2.
-/

/-- The sharp staircase upper bound ratio R(q) for WSEPT integral assignment comparison. -/
noncomputable def wsept_staircase_ratio (q : ℝ) : ℝ :=
  let L_k : ℕ → ℝ := fun k =>
    let a : ℝ := (1 + (1 : ℝ) / k) / 2
    a + Real.sqrt (a^2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q)
  1 + 1 / (2 * q * (⨅ (k : ℕ) (_ : 2 ≤ k), L_k k))
