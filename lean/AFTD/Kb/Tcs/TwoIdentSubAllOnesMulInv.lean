import AFTD.Prelude

/-!
# two_ident_sub_all_ones_mul_inv

Topic: graphs   Node: cd818461d550

Provenance: helper lemma. arXiv:2612.10969 Proposition 2.10

For any integer k ≥ 3, letting I be the k × k identity matrix over ℝ and J the k × k all-ones matrix over ℝ, the product of 2I - J and (1/2)I - (1/(2(k-2)))J is the identity matrix I.
-/

/-- The inverse of 2I_k - J_k is (1/2)I_k - (1/(2(k-2)))J_k for k >= 3. -/
theorem two_ident_sub_all_ones_mul_inv {k : ℕ} (hk : 3 ≤ k) :
    let I : Matrix (Fin k) (Fin k) ℝ := 1
    let J : Matrix (Fin k) (Fin k) ℝ := Matrix.of (fun _ _ => 1)
    (2 • I - J) * ((1 / 2 : ℝ) • I - (1 / (2 * ((k : ℝ) - 2))) • J) = 1 := by
  intro I J
  have h2I : (2 • I : Matrix (Fin k) (Fin k) ℝ) = (2 : ℝ) • I := by
    rw [← ofNat_smul_eq_nsmul ℝ 2 I]
  rw [h2I]
  have hJJ : J * J = (k : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply, Matrix.of_apply]
  set c : ℝ := 1 / 2
  set d : ℝ := 1 / (2 * ((k : ℝ) - 2))
  have hc : 2 * c = 1 := by
    dsimp [c]; ring
  have hd : -(2 * d) - c + d * (k : ℝ) = 0 := by
    have hk' : (k : ℝ) - 2 ≠ 0 := by
      have : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    dsimp [c, d]
    field_simp
    ring
  have h_exp : ((2 : ℝ) • I - J) * (c • I - d • J) =
      (2 * c) • (1 : Matrix (Fin k) (Fin k) ℝ) - (2 * d) • J - c • J + d • (J * J) := by
    dsimp [I]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_sub, smul_smul]
    rw [mul_comm c 2, mul_comm d 2]
    abel
  change ((2 : ℝ) • I - J) * (c • I - d • J) = 1
  rw [h_exp, hJJ, smul_smul, hc]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, one_mul]
  have h_zero : -(2 * d * J i j) - c * J i j + (d * (k : ℝ)) * J i j = 0 := by
    calc -(2 * d * J i j) - c * J i j + (d * (k : ℝ)) * J i j
      _ = (-(2 * d) - c + d * (k : ℝ)) * J i j := by ring
      _ = 0 * J i j := by rw [hd]
      _ = 0 := by ring
  linarith
