import AFTD.Prelude

/-!
# book_crossing_optimization_ineq

Topic: graphs   Node: aa43891b718e

Provenance: helper lemma. arXiv:2612.44632 Proof of Theorem 3 (a)

For every real number x ≥ 2 and m = ⌊x⌋, the inequality x(x - 1)(x - 2) ≤ m(m - 1)(3x - 2m - 2) holds.
-/

/-- The polynomial optimization inequality m(m-1)(3x-2m-2) ≥ x(x-1)(x-2) for m = ⌊x⌋ and x ≥ 2. -/
theorem book_crossing_optimization_ineq (x : ℝ) (hx : 2 ≤ x) :
    let m : ℝ := (⌊x⌋ : ℝ)
    x * (x - 1) * (x - 2) ≤ m * (m - 1) * (3 * x - 2 * m - 2) := by
  intro m
  have hm_le : m ≤ x := Int.floor_le x
  have hlt : x < m + 1 := Int.lt_floor_add_one x
  have hm2 : (2 : ℝ) ≤ m := by
    change (2 : ℝ) ≤ (⌊x⌋ : ℝ)
    have : (2 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr hx
    exact_mod_cast this
  have h1 : 0 ≤ x - m := by linarith
  have h2 : 0 ≤ m + 1 - x := by linarith
  have h3 : 0 ≤ x + 2 * m - 2 := by linarith
  have h_prod : 0 ≤ (x - m) * (m + 1 - x) * (x + 2 * m - 2) :=
    mul_nonneg (mul_nonneg h1 h2) h3
  have h_id : m * (m - 1) * (3 * x - 2 * m - 2) - x * (x - 1) * (x - 2) =
      (x - m) * (m + 1 - x) * (x + 2 * m - 2) := by
    ring
  linarith
