import AFTD.Prelude
import AFTD.Kb.Tcs.QarySymmetricCriticalOrder

/-!
# qary_symmetric_critical_order_gt_one

Topic: information   Node: 093ee632bb00

Provenance: helper lemma. arXiv:2612.13851 Eq. (7)

For every natural number q ≥ 3 and real parameters v > 0 and u > 0 with u ≠ v, the critical order threshold satisfies 1 < qary_symmetric_critical_order q v u.
-/

/-- The critical order threshold ρ_c(W) strictly exceeds 1 for any q-ary symmetric channel with q ≥ 3. -/
theorem qary_symmetric_critical_order_gt_one
    (q : ℕ) (hq : 3 ≤ q) (v u : ℝ) (hv : 0 < v) (hu : 0 < u) (hne : u ≠ v) :
    1 < qary_symmetric_critical_order q v u := by
  have _ := hu
  dsimp [qary_symmetric_critical_order]
  have hq2 : (0 : ℝ) < (q : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hne' : v - u ≠ 0 := by
    intro h
    apply hne
    linarith
  have hsq : 0 < (v - u) ^ 2 := sq_pos_of_ne_zero hne'
  have hnum : 0 < 16 * v := by linarith
  have hden : 0 < 8 * v + 3 * ((q : ℝ) - 2) * (v - u) ^ 2 := by
    have h1 : 0 < 8 * v := by linarith
    have h2 : 0 < 3 * ((q : ℝ) - 2) * (v - u) ^ 2 := mul_pos (by linarith) hsq
    linarith
  have hz : 0 < 16 * v / (8 * v + 3 * ((q : ℝ) - 2) * (v - u) ^ 2) := div_pos hnum hden
  have hsqrt : 1 < √(1 + 16 * v / (8 * v + 3 * ((q : ℝ) - 2) * (v - u) ^ 2)) := by
    have h0 : (0 : ℝ) ≤ 1 := by norm_num
    rw [Real.lt_sqrt h0]
    have : (1 : ℝ) ^ 2 = 1 := by norm_num
    rw [this]
    linarith
  linarith
