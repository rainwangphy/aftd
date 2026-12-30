import AFTD.Prelude

/-!
# nat_choose_ratio_mono

Topic: combinatorics   Node: c0fbe5088286

Provenance: helper lemma. arXiv:2612.42426 Section 4, equation (5.78)

For any natural numbers r < R and i < j ≤ r, the binomial coefficients satisfy Nat.choose r j * Nat.choose R i ≤ Nat.choose r i * Nat.choose R j.
-/

private theorem nat_choose_ratio_mono_factorial_shift_le (a b c : ℕ) :
    Nat.factorial (c + a) * Nat.factorial (c + b) ≤
      Nat.factorial c * Nat.factorial (c + a + b) := by
  induction a with
  | zero => simp
  | succ a ih =>
      calc
        Nat.factorial (c + (a + 1)) * Nat.factorial (c + b)
            = (c + a + 1) * (Nat.factorial (c + a) * Nat.factorial (c + b)) := by
                rw [show c + (a + 1) = (c + a) + 1 by omega, Nat.factorial_succ]
                ring
        _ ≤ (c + a + 1) * (Nat.factorial c * Nat.factorial (c + a + b)) :=
                Nat.mul_le_mul_left _ ih
        _ ≤ (c + a + 1 + b) * (Nat.factorial c * Nat.factorial (c + a + b)) := by
                apply Nat.mul_le_mul_right
                omega
        _ = Nat.factorial c * Nat.factorial (c + (a + 1) + b) := by
                rw [show c + (a + 1) + b = (c + a + b) + 1 by omega, Nat.factorial_succ]
                ring

/-- Ratio monotonicity of binomial coefficients: choose r j * choose R i ≤ choose r i * choose R j for r < R and i < j ≤ r. -/
theorem nat_choose_ratio_mono (r R i j : ℕ) (hrR : r < R) (hij : i < j) (hjr : j ≤ r) :
    Nat.choose r j * Nat.choose R i ≤ Nat.choose r i * Nat.choose R j := by
  have hir : i ≤ r := le_trans (le_of_lt hij) hjr
  have hiR : i ≤ R := le_trans hir (le_of_lt hrR)
  have hjR : j ≤ R := le_trans hjr (le_of_lt hrR)
  have hshift := nat_choose_ratio_mono_factorial_shift_le (j - i) (R - r) (r - j)
  have h1 : r - j + (j - i) = r - i := by omega
  have h2 : r - j + (R - r) = R - j := by omega
  have h3 : r - i + (R - r) = R - i := by omega
  have hfact : Nat.factorial (r - i) * Nat.factorial (R - j) ≤
      Nat.factorial (r - j) * Nat.factorial (R - i) := by
    simpa only [h1, h2, h3] using hshift
  let X := Nat.factorial i * Nat.factorial j * Nat.factorial (r - j) * Nat.factorial (R - i)
  let Y := Nat.factorial i * Nat.factorial j * Nat.factorial (r - i) * Nat.factorial (R - j)
  have hY : Y ≤ X := by
    dsimp [X, Y]
    calc
      Nat.factorial i * Nat.factorial j * Nat.factorial (r - i) * Nat.factorial (R - j)
          = (Nat.factorial i * Nat.factorial j) *
              (Nat.factorial (r - i) * Nat.factorial (R - j)) := by ring
      _ ≤ (Nat.factorial i * Nat.factorial j) *
              (Nat.factorial (r - j) * Nat.factorial (R - i)) :=
                Nat.mul_le_mul_left _ hfact
      _ = Nat.factorial i * Nat.factorial j * Nat.factorial (r - j) * Nat.factorial (R - i) := by ring
  have hleft :
      (Nat.choose r j * Nat.choose R i) * X = Nat.factorial r * Nat.factorial R := by
    dsimp [X]
    calc
      (Nat.choose r j * Nat.choose R i) *
          (Nat.factorial i * Nat.factorial j * Nat.factorial (r - j) * Nat.factorial (R - i))
          = (Nat.choose r j * Nat.factorial j * Nat.factorial (r - j)) *
              (Nat.choose R i * Nat.factorial i * Nat.factorial (R - i)) := by ring
      _ = Nat.factorial r * Nat.factorial R := by
        rw [Nat.choose_mul_factorial_mul_factorial hjr,
            Nat.choose_mul_factorial_mul_factorial hiR]
  have hright :
      (Nat.choose r i * Nat.choose R j) * Y = Nat.factorial r * Nat.factorial R := by
    dsimp [Y]
    calc
      (Nat.choose r i * Nat.choose R j) *
          (Nat.factorial i * Nat.factorial j * Nat.factorial (r - i) * Nat.factorial (R - j))
          = (Nat.choose r i * Nat.factorial i * Nat.factorial (r - i)) *
              (Nat.choose R j * Nat.factorial j * Nat.factorial (R - j)) := by ring
      _ = Nat.factorial r * Nat.factorial R := by
        rw [Nat.choose_mul_factorial_mul_factorial hir,
            Nat.choose_mul_factorial_mul_factorial hjR]
  have hAXle : (Nat.choose r j * Nat.choose R i) * X ≤
      (Nat.choose r i * Nat.choose R j) * X := by
    calc
      (Nat.choose r j * Nat.choose R i) * X = Nat.factorial r * Nat.factorial R := hleft
      _ = (Nat.choose r i * Nat.choose R j) * Y := hright.symm
      _ ≤ (Nat.choose r i * Nat.choose R j) * X := Nat.mul_le_mul_left _ hY
  have hXpos : 0 < X := by
    dsimp [X]
    positivity
  exact Nat.le_of_mul_le_mul_right hAXle hXpos
