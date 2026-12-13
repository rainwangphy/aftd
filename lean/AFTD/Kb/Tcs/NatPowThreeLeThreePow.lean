import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# nat_pow_three_le_three_pow

Topic: data_structures   Node: 46a8fa415af3

Provenance: helper lemma. folklore

For every positive integer x, x ^ 3 ≤ 3 ^ x.
-/

/-- For any positive integer x, x^3 ≤ 3^x. -/
theorem nat_pow_three_le_three_pow (x : ℕ) (hx : 1 ≤ x) : x ^ 3 ≤ 3 ^ x := by
  have hstep : ∀ m : ℕ, 3 ≤ m → (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
    intro m hm
    have hmz : (3 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have h : ((m + 1 : ℕ) : ℤ) ^ 3 ≤ 3 * ((m : ℕ) : ℤ) ^ 3 := by
      push_cast
      ring_nf
      nlinarith [sq_nonneg (m : ℤ), hmz]
    exact_mod_cast h
  have h : ∀ k : ℕ, (k + 3) ^ 3 ≤ 3 ^ (k + 3) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
        have hs : (k + 3 + 1) ^ 3 ≤ 3 * (k + 3) ^ 3 := hstep (k + 3) (by omega)
        calc
          (k + 1 + 3) ^ 3 = (k + 3 + 1) ^ 3 := by ring
          _ ≤ 3 * (k + 3) ^ 3 := hs
          _ ≤ 3 * 3 ^ (k + 3) := Nat.mul_le_mul_left 3 ih
          _ = 3 ^ (k + 1 + 3) := by
            rw [pow_succ]
            ring
  rcases x with _ | _ | _ | k
  · omega
  · norm_num
  · norm_num
  · exact h k
