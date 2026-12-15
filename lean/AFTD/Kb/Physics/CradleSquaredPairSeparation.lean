import AFTD.Prelude

/-!
# cradle_squared_pair_separation

Topic: classical_mechanics   Node: 8364d53e469e

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

For nonnegative reals a,b,u,v with |a−u|≤4 and |b−v|≤4, r≥1 and g≥8, if |a−b|≥g r, then (|a²−u²|+|b²−v²|)/|a²−b²|≤16/(g r).
-/

theorem cradle_squared_pair_separation {a b u v r g : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (au : |a-u| ≤ 4) (bv : |b-v| ≤ 4)
    (pr : 1 ≤ r) (pg : 8 ≤ g) (sep : g*r ≤ |a-b|) :
    (|a^2-u^2|+|b^2-v^2|)/|a^2-b^2| ≤ 16/(g*r) := by
  have habs_le : |a - b| ≤ a + b := by
    rw [abs_le]
    constructor <;> linarith
  have hgr_ge : 8 ≤ g * r := by nlinarith [pr, pg]
  have hsep8 : 8 ≤ |a - b| := le_trans hgr_ge sep
  have hS8 : 8 ≤ a + b := le_trans hsep8 habs_le

  have hu_le : u ≤ a + 4 := by linarith [(abs_le.mp au).1]
  have hv_le : v ≤ b + 4 := by linarith [(abs_le.mp bv).1]

  have ha_sq : |a^2 - u^2| ≤ 4 * (a + u) := by
    calc
      |a^2 - u^2| = |(a - u) * (a + u)| := by
        rw [show a^2 - u^2 = (a - u) * (a + u) by ring]
      _ = |a - u| * |a + u| := abs_mul _ _
      _ = |a - u| * (a + u) := by
        rw [abs_of_nonneg (show 0 ≤ a + u by linarith)]
      _ ≤ 4 * (a + u) := mul_le_mul_of_nonneg_right au (by linarith)
  have hb_sq : |b^2 - v^2| ≤ 4 * (b + v) := by
    calc
      |b^2 - v^2| = |(b - v) * (b + v)| := by
        rw [show b^2 - v^2 = (b - v) * (b + v) by ring]
      _ = |b - v| * |b + v| := abs_mul _ _
      _ = |b - v| * (b + v) := by
        rw [abs_of_nonneg (show 0 ≤ b + v by linarith)]
      _ ≤ 4 * (b + v) := mul_le_mul_of_nonneg_right bv (by linarith)

  have hN : |a^2 - u^2| + |b^2 - v^2| ≤ 16 * (a + b) := by
    calc
      |a^2 - u^2| + |b^2 - v^2| ≤ 4 * (a + u) + 4 * (b + v) :=
        add_le_add ha_sq hb_sq
      _ = 4 * (a + b + u + v) := by ring
      _ ≤ 4 * (2 * (a + b) + 8) := by
        have hbase : a + b + u + v ≤ 2 * (a + b) + 8 := by linarith
        exact mul_le_mul_of_nonneg_left hbase (by norm_num)
      _ ≤ 16 * (a + b) := by nlinarith

  have hD : |a^2 - b^2| = |a - b| * (a + b) := by
    calc
      |a^2 - b^2| = |(a - b) * (a + b)| := by
        rw [show a^2 - b^2 = (a - b) * (a + b) by ring]
      _ = |a - b| * |a + b| := abs_mul _ _
      _ = |a - b| * (a + b) := by
        rw [abs_of_nonneg (show 0 ≤ a + b by linarith)]

  have hDpos : 0 < |a^2 - b^2| := by
    rw [hD]
    exact mul_pos (by linarith) (by linarith)

  have hden_ge : g * r * (a + b) ≤ |a^2 - b^2| := by
    rw [hD]
    exact mul_le_mul_of_nonneg_right sep (by linarith)

  have hgr_pos : 0 < g * r := by
    have hg0 : 0 < g := by linarith
    have hr0 : 0 < r := by linarith
    positivity

  have hgr_ne : g * r ≠ 0 := ne_of_gt hgr_pos
  have hS_ne : a + b ≠ 0 := by linarith

  calc
    (|a^2 - u^2| + |b^2 - v^2|) / |a^2 - b^2|
        ≤ (16 * (a + b)) / |a^2 - b^2| := by
          exact div_le_div_of_nonneg_right hN (le_of_lt hDpos)
    _ ≤ (16 * (a + b)) / (g * r * (a + b)) := by
          exact div_le_div_of_nonneg_left (by positivity)
            (mul_pos hgr_pos (by linarith)) hden_ge
    _ = 16 / (g * r) := by
          field_simp [hgr_ne, hS_ne]
