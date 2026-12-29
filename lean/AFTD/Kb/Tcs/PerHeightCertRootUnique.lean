import AFTD.Prelude

/-!
# per_height_cert_root_unique

Topic: online_algorithms   Node: 889d50522f81

Provenance: helper lemma. arXiv:2612.35875, Section 6, text after Theorem 6.1

For every real number t > 2, there is a unique root q in the open interval (0, 1) satisfying q + 1/q = t.
-/

lemma per_height_cert_root_unique_aux (y q : ℝ) (hy : 0 < y ∧ y < 1) (hq : 0 < q ∧ q < 1)
    (heq : y + 1 / y = q + 1 / q) : y = q := by
  have hy0 : y ≠ 0 := ne_of_gt hy.1
  have hq0 : q ≠ 0 := ne_of_gt hq.1
  have hy1 : y * (1 / y) = 1 := mul_one_div_cancel hy0
  have hq1 : q * (1 / q) = 1 := mul_one_div_cancel hq0
  have h_prod : (y - q) * (y * q - 1) = 0 := by
    have h_alg : (y - q) * (y * q - 1) = y * q * (y + 1 / y - (q + 1 / q)) := by
      calc (y - q) * (y * q - 1)
        _ = y^2 * q + q * 1 - (y * q^2 + y * 1) := by ring
        _ = y^2 * q + q * (y * (1 / y)) - (y * q^2 + y * (q * (1 / q))) := by rw [hy1, hq1]
        _ = y * q * (y + 1 / y - (q + 1 / q)) := by ring
    rw [h_alg, heq, sub_self, mul_zero]
  cases mul_eq_zero.mp h_prod with
  | inl h => exact sub_eq_zero.mp h
  | inr h =>
    have hyq : y * q < 1 := by
      calc y * q < 1 * 1 := mul_lt_mul hy.2 (le_of_lt hq.2) hq.1 zero_le_one
      _ = 1 := by ring
    have : y * q - 1 < 0 := by linarith
    linarith

/-- For t > 2, q + 1/q = t has a unique root in (0, 1). -/
theorem per_height_cert_root_unique (t : ℝ) (ht : 2 < t) : ∃! q : ℝ, 0 < q ∧ q < 1 ∧ q + 1 / q = t := by
  have ht_pos : 0 < t := by linarith
  have h_disc_pos : 0 < t^2 - 4 := by nlinarith
  have h_disc_nonneg : 0 ≤ t^2 - 4 := le_of_lt h_disc_pos
  let q := (t - Real.sqrt (t^2 - 4)) / 2
  have h_sqrt_lt : Real.sqrt (t^2 - 4) < t := by
    rw [Real.sqrt_lt' ht_pos]
    linarith
  have hq1 : 0 < q := by
    dsimp [q]
    linarith
  have hq2 : q < 1 := by
    have ht2 : 0 ≤ t - 2 := by linarith
    have h_lt : t - 2 < Real.sqrt (t^2 - 4) := by
      rw [Real.lt_sqrt ht2]
      nlinarith
    dsimp [q]
    linarith
  have hq3 : q + 1 / q = t := by
    have hs2 : (Real.sqrt (t^2 - 4)) ^ 2 = t^2 - 4 := Real.sq_sqrt h_disc_nonneg
    let q' := (t + Real.sqrt (t^2 - 4)) / 2
    have h_prod : q * q' = 1 := by
      dsimp [q, q']
      calc ((t - Real.sqrt (t^2 - 4)) / 2) * ((t + Real.sqrt (t^2 - 4)) / 2)
        _ = (t^2 - (Real.sqrt (t^2 - 4))^2) / 4 := by ring
        _ = (t^2 - (t^2 - 4)) / 4 := by rw [hs2]
        _ = 1 := by ring
    have h_inv : 1 / q = q' := by
      rw [one_div, inv_eq_of_mul_eq_one_right h_prod]
    dsimp [q]
    rw [h_inv]
    dsimp [q']
    ring
  refine ⟨q, ⟨hq1, hq2, hq3⟩, ?_⟩
  rintro y ⟨hy1, hy2, hy3⟩
  have heq : y + 1 / y = q + 1 / q := by rw [hy3, hq3]
  exact per_height_cert_root_unique_aux y q ⟨hy1, hy2⟩ ⟨hq1, hq2⟩ heq
