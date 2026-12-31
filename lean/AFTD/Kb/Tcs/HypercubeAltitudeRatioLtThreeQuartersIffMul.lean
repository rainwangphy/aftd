import AFTD.Prelude
import AFTD.Kb.Tcs.Altitude
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype

/-!
# hypercube_altitude_ratio_lt_three_quarters_iff_mul

Topic: graphs   Node: 7d1e222d60d4

Provenance: helper lemma. arXiv:2612.43876 Sec. 6, question 3

For every integer m ≥ 1, the rational ratio (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4 if and only if 4 * altitude (boolean_hypercube_graph m) < 3 * m.
-/

/-- Equivalence of the altitude ratio bound to the cleared-denominator integer inequality 4 * f(Q_m) < 3 * m. -/
theorem hypercube_altitude_ratio_lt_three_quarters_iff_mul (m : ℕ) (hm : 1 ≤ m) :
    ((altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4) ↔
      4 * altitude (boolean_hypercube_graph m) < 3 * m := by
  have hm0 : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  have h4 : (0 : ℚ) < 4 := by norm_num
  rw [div_lt_div_iff₀ hm0 h4]
  have h1 : (altitude (boolean_hypercube_graph m) : ℚ) * 4 = (4 * altitude (boolean_hypercube_graph m) : ℕ) := by
    push_cast; ring
  have h2 : (3 : ℚ) * m = (3 * m : ℕ) := by push_cast; ring
  rw [h1, h2, Nat.cast_lt]
