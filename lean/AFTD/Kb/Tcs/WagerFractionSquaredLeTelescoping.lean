import AFTD.Prelude

/-!
# wager_fraction_squared_le_telescoping

Topic: computability   Node: 660e810dfc62

Provenance: helper lemma. arXiv:2611.31004 Lemma 2

For any nonnegative rational numbers x and y with x ≤ y and y - x ≤ 1/2, (y - x) / (4 * (1 + x)^2) ≤ (1 / (1 + x) - 1 / (1 + y)) / 2.
-/

/-- Algebraic inequality for squaring wager fractions: (y - x) / (4 * (1 + x)^2) <= (1 / (1 + x) - 1 / (1 + y)) / 2. -/
lemma wager_fraction_squared_le_telescoping (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) (hdiff : y - x ≤ 1 / 2) :
    (y - x) / (4 * (1 + x)^2) ≤ (1 / (1 + x) - 1 / (1 + y)) / 2 := by
  have hx1 : (0:ℚ) < 1 + x := by nlinarith
  have hy1 : (0:ℚ) < 1 + y := by nlinarith
  have hne1 : (1:ℚ) + x ≠ 0 := ne_of_gt hx1
  have hne2 : (1:ℚ) + y ≠ 0 := ne_of_gt hy1
  field_simp [hne1, hne2]
  nlinarith [hx, hxy, hdiff]
