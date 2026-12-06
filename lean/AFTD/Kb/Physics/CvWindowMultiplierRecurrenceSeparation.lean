import AFTD.Prelude

/-!
# cv_window_multiplier_recurrence_separation

Topic: quantum_mechanics   Node: 7adb28f66dbf

Provenance: helper lemma. Critical-window campaign OP-3076

For two real sequences satisfying the displayed affine recurrences, if A exceeds one, B is nonnegative, and A plus four B is less than four, then for every natural k some term of the right sequence is larger than the kth power of the corresponding term of the left sequence.
-/

theorem cv_window_multiplier_recurrence_separation (A B : ℝ) (L R : ℕ → ℝ)
    (ha : 1 < A) (hb : 0 ≤ B) (hbound : A + 4*B < 4)
    (hL0 : L 0 = A+B) (hR0 : R 0 = A+B)
    (hL : ∀ n, L (n+1) = A+B*L n) (hR : ∀ n, R (n+1) = B+A*R n) :
    ∀ k : ℕ, ∃ n : ℕ, (L n)^k < R n := by
  have apos : 0 < A := by linarith
  have bounds : ∀ n, 0 < L n ∧ L n < 4 := by
    intro n
    induction n with
    | zero => rw [hL0]; constructor <;> nlinarith
    | succ n ih =>
      rw [hL]
      constructor
      · have : 0 ≤ B*L n := mul_nonneg hb ih.1.le
        linarith
      · have : B*L n ≤ B*4 := mul_le_mul_of_nonneg_left ih.2.le hb
        nlinarith
  have rlower : ∀ n, A^n ≤ R n := by
    intro n
    induction n with
    | zero => rw [pow_zero,hR0]; linarith
    | succ n ih =>
      rw [pow_succ,hR]
      have : A*(A^n) ≤ A*(R n) := mul_le_mul_of_nonneg_left ih apos.le
      nlinarith
  intro k
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((4:ℝ)^k) ha
  have power : (L n)^k ≤ (4:ℝ)^k := by
    gcongr
    · exact (bounds n).1.le
    · exact (bounds n).2.le
  exact ⟨n,lt_of_le_of_lt power (lt_of_lt_of_le hn (rlower n))⟩
