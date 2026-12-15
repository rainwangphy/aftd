import AFTD.Prelude
import AFTD.Kb.Physics.CradleLogNormFirstVariation

/-!
# cradle_log_cubic_error

Topic: classical_mechanics   Node: 2f5be54ba4d7

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let 0≤e≤1/100. If |r−1|≤4e and |r−1−a|≤4e², then |log r−(r−1)+a²/2|≤160e³.
-/

theorem cradle_log_cubic_error {e r a : ℝ} (pe : 0 ≤ e) (se : e ≤ 1/100)
    (h : |r-1| ≤ 4*e) (k : |r-1-a| ≤ 4*e^2) :
    |Real.log r - (r-1) + a^2/2| ≤ 160*e^3 := by
  have hr : |1 - r| = |r - 1| := abs_sub_comm 1 r
  have hlt : |1 - r| < 1 := by
    rw [hr]
    linarith
  have hT := Real.abs_log_sub_add_sum_range_le hlt 2
  have hT_eq : ∑ i ∈ Finset.range 2, (1 - r) ^ (i + 1) / (↑i + 1 : ℝ) + Real.log (1 - (1 - r)) =
      Real.log r - (r - 1) + (r - 1)^2 / 2 := by
    have : 1 - (1 - r) = r := by ring
    rw [this]
    simp [Finset.sum_range_succ]
    ring
  rw [hT_eq] at hT
  have h_taylor : |Real.log r - (r - 1) + (r - 1)^2 / 2| ≤ 128 * e^3 := by
    have hpos : 0 < 1 - |1 - r| := by
      rw [hr]
      linarith
    have hdiv : |1 - r| ^ 3 / (1 - |1 - r|) ≤ 128 * e ^ 3 := by
      rw [div_le_iff₀ hpos]
      have h3 : |1 - r| ^ 3 ≤ 64 * e ^ 3 := by
        have : |1 - r| ^ 3 ≤ (4 * e) ^ 3 := by
          have : 0 ≤ |1 - r| := abs_nonneg _
          rw [hr]
          gcongr
        linarith
      have h5 : 1 / 2 ≤ 1 - |1 - r| := by
        rw [hr]
        linarith
      have he3 : 0 ≤ e ^ 3 := by positivity
      calc
        |1 - r| ^ 3 ≤ 64 * e ^ 3 := h3
        _ = 128 * e ^ 3 * (1 / 2) := by ring
        _ ≤ 128 * e ^ 3 * (1 - |1 - r|) := by gcongr
    exact hT.trans hdiv
  have h_diff : |a^2 / 2 - (r - 1)^2 / 2| ≤ 18 * e^3 := by
    have h1 : |a + (r - 1)| ≤ 9 * e := by
      rw [abs_le] at *
      constructor <;> nlinarith
    have h2 : |a - (r - 1)| ≤ 4 * e^2 := by
      rw [abs_sub_comm]
      exact k
    have id1 : a^2 / 2 - (r - 1)^2 / 2 = (a - (r - 1)) * (a + (r - 1)) / 2 := by ring
    rw [id1, abs_div, abs_mul]
    have : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    rw [this]
    have h3 : |a - (r - 1)| * |a + (r - 1)| ≤ (4 * e^2) * (9 * e) := by
      apply mul_le_mul h2 h1 (abs_nonneg _)
      positivity
    linarith
  have h_comb : Real.log r - (r - 1) + a^2 / 2 =
      (Real.log r - (r - 1) + (r - 1)^2 / 2) + (a^2 / 2 - (r - 1)^2 / 2) := by ring
  rw [h_comb]
  have h_tri := abs_add_le (Real.log r - (r - 1) + (r - 1)^2 / 2) (a^2 / 2 - (r - 1)^2 / 2)
  have he3 : 0 ≤ e^3 := by positivity
  linarith
