import AFTD.Prelude

/-!
# pinwheel_seven_residual_two_team_density

Topic: algorithms   Node: 8c4c515c884d

Provenance: helper lemma. Helper for OP-2742; experiments 48320.

If 6≤c<d and y,z≥1 have y/c+z/d≥9/40, then y/ceil(c/7)+z/ceil(d/7)≥1.
-/

namespace PinwheelSeven

lemma qpos {p : ℕ} (hp : 1 ≤ p) : 0 < (p+6)/7 := by omega
lemma nine_bound {p : ℕ} (hp : 9 ≤ p) : 9 * ((p+6)/7) ≤ 2*p := by omega
lemma ten_bound {p : ℕ} (hp : 10 ≤ p) : 5 * ((p+6)/7) ≤ p := by omega

lemma ratio (C x p q : ℝ) (hx : 0 ≤ x) (hp : 0 < p) (hq : 0 < q)
    (h : C*q ≤ p) : C * (x / p) ≤ x / q := by
  have H : C*x/p ≤ x/q := (div_le_div_iff₀ hp hq).2 (by
    have hprod := mul_nonneg hx (sub_nonneg.mpr h)
    nlinarith)
  simpa only [mul_div_assoc] using H

lemma bound_nine (p x : ℕ) (hp : 9 ≤ p) :
    (9 : ℝ)/2 * ((x : ℝ) / p) ≤ (x : ℝ) / ((p+6)/7 : ℕ) := by
  have hq := qpos (by omega : 1 ≤ p)
  have hn : (9 : ℝ) * (((p+6)/7 : ℕ) : ℝ) ≤ 2*(p : ℝ) := by
    exact_mod_cast nine_bound hp
  apply ratio ((9 : ℝ)/2) x p ((p+6)/7 : ℕ) (by positivity) (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hq)
  nlinarith

lemma bound_ten (p x : ℕ) (hp : 10 ≤ p) :
    (5 : ℝ) * ((x : ℝ) / p) ≤ (x : ℝ) / ((p+6)/7 : ℕ) := by
  have hq := qpos (by omega : 1 ≤ p)
  have hn : (5 : ℝ) * (((p+6)/7 : ℕ) : ℝ) ≤ (p : ℝ) := by
    exact_mod_cast ten_bound hp
  exact ratio 5 x p ((p+6)/7 : ℕ) (by positivity) (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hq) hn

end PinwheelSeven

theorem pinwheel_seven_residual_two_team_density (c d y z : ℕ)
    (hc : 6 ≤ c) (hd : c < d) (hy : 1 ≤ y) (hz : 1 ≤ z)
    (hD : (9 : ℝ)/40 ≤ (y : ℝ)/c + (z : ℝ)/d) :
    (1 : ℝ) ≤ (y : ℝ) / ((c+6)/7 : ℕ) + (z : ℝ) / ((d+6)/7 : ℕ) := by
  have hdpos : 0 < ((d+6)/7 : ℕ) := PinwheelSeven.qpos (by omega)
  have hznonneg : 0 ≤ (z : ℝ) / ((d+6)/7 : ℕ) := by positivity
  by_cases hc8 : c ≤ 7
  · have hceq : (c+6)/7 = 1 := by omega
    rw [hceq]
    have hyr : (1 : ℝ) ≤ y := by exact_mod_cast hy
    norm_num
    linarith
  · by_cases hc8eq : c = 8
    · subst c
      have hq : (8+6)/7 = 2 := by decide
      rw [hq]
      by_cases hy2 : 2 ≤ y
      · have hyr : (2 : ℝ) ≤ y := by exact_mod_cast hy2
        norm_num
        linarith
      · have hy1 : y = 1 := by omega
        subst y
        by_cases hd9 : d = 9
        · subst d
          have hq9 : (9+6)/7 = 2 := by decide
          rw [hq9]
          have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz
          norm_num
          linarith
        · have hten : 10 ≤ d := by omega
          have hz5 := PinwheelSeven.bound_ten d z hten
          norm_num at hD ⊢
          linarith
    · have h9 : 9 ≤ c := by omega
      have hy9 := PinwheelSeven.bound_nine c y h9
      have hz9 := PinwheelSeven.bound_nine d z (by omega)
      linarith
