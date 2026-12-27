import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412Diff

/-!
# op3412_diff_bound

Topic: combinatorics   Node: 3287873b2763

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

The sum of the kth centered differences of the mth power at two opposite integers is nonnegative. At k=m it is at least twice 2^m times m factorial.
-/

private theorem op3412_diff_mul (m k : ℕ) (z : ℤ) :
    op3412_diff (m+1) (k+1) z = z * op3412_diff m (k+1) z +
      ((k : ℤ) + 1) * (op3412_diff m k (z+1) + op3412_diff m k (z-1)) := by
  induction k generalizing z with
  | zero =>
    simp only [op3412_diff, pow_succ, Nat.cast_zero]
    ring
  | succ k ih =>
    rw [op3412_diff, ih, ih]
    simp only [op3412_diff, Nat.cast_succ]
    ring

private theorem op3412_diff_sign (m k : ℕ) (z : ℤ) :
    ((if k = m then 2^(m+1) * (m.factorial : ℤ) else 0) ≤
      op3412_diff m k z + op3412_diff m k (-z)) ∧
    (0 ≤ z → 0 ≤ op3412_diff m k z - op3412_diff m k (-z)) := by
  induction m generalizing k z with
  | zero =>
    have hc (j : ℕ) (x : ℤ) : op3412_diff 0 (j+1) x = 0 := by
      induction j generalizing x with
      | zero => simp [op3412_diff]
      | succ j ih => rw [op3412_diff, ih, ih, sub_self]
    cases k with
    | zero => norm_num [op3412_diff]
    | succ k => simp [hc]
  | succ m ih =>
    have hmul : 0 ≤ z * (op3412_diff m k z - op3412_diff m k (-z)) := by
      rcases le_total 0 z with h | h
      · exact mul_nonneg h ((ih k z).2 h)
      · apply mul_nonneg_of_nonpos_of_nonpos h
        have hh := (ih k (-z)).2 (neg_nonneg.mpr h)
        rw [neg_neg] at hh
        omega
    have hsum : 0 ≤ op3412_diff m k z + op3412_diff m k (-z) := by
      refine le_trans ?_ (ih k z).1
      split <;> positivity
    cases k with
    | zero =>
      simp only [op3412_diff, pow_succ, Nat.zero_ne_add_one, ↓reduceIte] at *
      constructor
      · nlinarith [hmul]
      · intro hz
        nlinarith [mul_nonneg hz hsum]
    | succ k =>
      rw [op3412_diff_mul, op3412_diff_mul, show -z+1 = -(z-1) by ring,
        show -z-1 = -(z+1) by ring]
      have hk : 0 ≤ (k : ℤ) + 1 := by positivity
      constructor
      · have hh := add_nonneg hmul
          (mul_nonneg hk (add_nonneg
            (sub_nonneg.mpr (ih k (z+1)).1) (sub_nonneg.mpr (ih k (z-1)).1)))
        by_cases hkm : k = m
        · subst k
          simp only [↓reduceIte, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
            pow_succ] at hh ⊢
          linarith only [hh]
        · simp only [Nat.succ.injEq, hkm, ↓reduceIte] at hh ⊢
          linarith only [hh]
      · intro hz
        by_cases he : z = 0
        · subst z
          simp
        have hh := add_nonneg (mul_nonneg hz hsum)
          (mul_nonneg hk (add_nonneg ((ih k (z+1)).2 (by omega))
            ((ih k (z-1)).2 (by omega))))
        linarith only [hh]

theorem op3412_diff_bound (m k : ℕ) (z : ℤ) :
    (if k = m then 2^(m+1) * (m.factorial : ℤ) else 0) ≤
      op3412_diff m k z + op3412_diff m k (-z) :=
  (op3412_diff_sign m k z).1
