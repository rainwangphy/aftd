import AFTD.Prelude

/-!
# wsept_staircase_L_k

Topic: approximation   Node: 81d1b2908299

Provenance: original. Related work: arXiv:2611.30731

For a natural number k and a real number q, wsept_staircase_L_k k q is defined as a + Real.sqrt (a^2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q), where a = (1 + 1 / (k : ℝ)) / 2.
-/

/-- Staircase envelope level L_k for natural number k and variance parameter q in WSEPT scheduling. -/
noncomputable def wsept_staircase_L_k (k : ℕ) (q : ℝ) : ℝ :=
  let a : ℝ := (1 + (1 : ℝ) / k) / 2
  a + Real.sqrt (a^2 + (k : ℝ) + 1 / (k : ℝ) + 1 / q)
