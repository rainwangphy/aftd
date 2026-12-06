import AFTD.Prelude

/-!
# pow_mul_one_sub_pow_le

Topic: combinatorics   Node: 520e156ea927

Provenance: helper lemma. arXiv:2612.05804 Lemma 7

For positive integers r, s ≥ 1 and any real a ∈ [0, 1], the quantity a^r * (1 - a)^s is at most r^r * s^s / (r + s)^(r + s).
-/

/-- Univariate maximum of a^r (1-a)^s on [0, 1]. -/
theorem pow_mul_one_sub_pow_le (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : a ^ r * (1 - a) ^ s ≤ (r : ℝ) ^ r * (s : ℝ) ^ s / ((r + s : ℝ) ^ (r + s)) := by
  set R : ℝ := (r : ℝ)
  set S : ℝ := (s : ℝ)
  set N : ℝ := R + S
  set w1 : ℝ := R / N
  set w2 : ℝ := S / N
  set p1 : ℝ := a / R
  set p2 : ℝ := (1 - a) / S

  have hr0 : 0 < R := Nat.cast_pos.mpr hr
  have hs0 : 0 < S := Nat.cast_pos.mpr hs
  have hN0 : 0 < N := add_pos hr0 hs0
  have hw1_nonneg : 0 ≤ w1 := div_nonneg hr0.le hN0.le
  have hw2_nonneg : 0 ≤ w2 := div_nonneg hs0.le hN0.le
  have hp1_nonneg : 0 ≤ p1 := div_nonneg ha0 hr0.le
  have hp2_nonneg : 0 ≤ p2 := div_nonneg (by linarith) hs0.le

  have hw : w1 + w2 = 1 := by
    dsimp [w1, w2, N]
    rw [← add_div, div_self hN0.ne']

  have h_amgm := Real.geom_mean_le_arith_mean2_weighted hw1_nonneg hw2_nonneg hp1_nonneg hp2_nonneg hw

  have h_arith : w1 * p1 + w2 * p2 = 1 / N := by
    dsimp [w1, w2, p1, p2]
    have h1 : (R / N) * (a / R) = a / N := by
      rw [div_mul_div_comm, mul_comm R a, ← div_mul_div_comm, div_self hr0.ne', mul_one]
    have h2 : (S / N) * ((1 - a) / S) = (1 - a) / N := by
      rw [div_mul_div_comm, mul_comm S (1 - a), ← div_mul_div_comm, div_self hs0.ne', mul_one]
    rw [h1, h2, ← add_div]
    ring

  rw [h_arith] at h_amgm

  have h_prod_nonneg : 0 ≤ p1 ^ w1 * p2 ^ w2 :=
    mul_nonneg (Real.rpow_nonneg hp1_nonneg w1) (Real.rpow_nonneg hp2_nonneg w2)

  have h_pow := Real.rpow_le_rpow h_prod_nonneg h_amgm hN0.le

  have h_lhs : (p1 ^ w1 * p2 ^ w2) ^ N = (p1 ^ R) * (p2 ^ S) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hp1_nonneg w1) (Real.rpow_nonneg hp2_nonneg w2)]
    rw [← Real.rpow_mul hp1_nonneg, ← Real.rpow_mul hp2_nonneg]
    have hw1N : w1 * N = R := by
      dsimp [w1]
      exact div_mul_cancel₀ R hN0.ne'
    have hw2N : w2 * N = S := by
      dsimp [w2]
      exact div_mul_cancel₀ S hN0.ne'
    rw [hw1N, hw2N]

  have h_rhs : (1 / N) ^ N = 1 / N ^ N := by
    rw [Real.div_rpow zero_le_one hN0.le, Real.one_rpow]

  rw [h_lhs, h_rhs] at h_pow

  have hp1_pow : p1 ^ R = a ^ R / R ^ R := by
    dsimp [p1]
    exact Real.div_rpow ha0 hr0.le R

  have hp2_pow : p2 ^ S = (1 - a) ^ S / S ^ S := by
    dsimp [p2]
    exact Real.div_rpow (by linarith) hs0.le S

  rw [hp1_pow, hp2_pow] at h_pow

  have hR_pos : 0 < R ^ R := Real.rpow_pos_of_pos hr0 R
  have hS_pos : 0 < S ^ S := Real.rpow_pos_of_pos hs0 S
  have hRS_pos : 0 < R ^ R * S ^ S := mul_pos hR_pos hS_pos

  have h_alg : (a ^ R / R ^ R) * ((1 - a) ^ S / S ^ S) = (a ^ R * (1 - a) ^ S) / (R ^ R * S ^ S) := by
    rw [div_mul_div_comm]

  rw [h_alg] at h_pow
  rw [div_le_iff₀ hRS_pos] at h_pow

  have h_pow_final : a ^ R * (1 - a) ^ S ≤ R ^ R * S ^ S / N ^ N := by
    have h_ring : 1 / N ^ N * (R ^ R * S ^ S) = R ^ R * S ^ S / N ^ N := by ring
    linarith

  have ha_rpow : a ^ R = a ^ r := Real.rpow_natCast a r
  have h1a_rpow : (1 - a) ^ S = (1 - a) ^ s := Real.rpow_natCast (1 - a) s
  have hR_rpow : R ^ R = (r : ℝ) ^ r := Real.rpow_natCast R r
  have hS_rpow : S ^ S = (s : ℝ) ^ s := Real.rpow_natCast S s

  have hN_rpow : N ^ N = ((r + s : ℝ) ^ (r + s)) := by
    have hN_cast : N = ((r + s : ℕ) : ℝ) := by
      dsimp [N, R, S]
      push_cast
      rfl
    nth_rw 2 [hN_cast]
    exact Real.rpow_natCast N (r + s)

  rw [ha_rpow, h1a_rpow, hR_rpow, hS_rpow, hN_rpow] at h_pow_final
  exact h_pow_final
