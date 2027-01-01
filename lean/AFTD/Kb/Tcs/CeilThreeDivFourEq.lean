import AFTD.Prelude

/-!
# ceil_three_div_four_eq

Topic: graphs   Node: ffd37d04766c

Provenance: helper lemma. arXiv:2612.43876 Section 4 (proof of Theorem 5)

For every natural number d, the ceiling of (3 * (d : ℚ)) / 4 as a natural number equals 3 * (d / 4) + (d % 4).
-/

/-- Arithmetic identity: for all d, ⌈3d/4⌉ = 3 * (d / 4) + (d % 4). -/
theorem ceil_three_div_four_eq (d : ℕ) :
    Nat.ceil ((3 * (d : ℚ)) / 4) = 3 * (d / 4) + (d % 4) := by
  have hd : (d : ℚ) = 4 * ((d / 4 : ℕ) : ℚ) + ((d % 4 : ℕ) : ℚ) := by
    exact_mod_cast (Nat.div_add_mod d 4).symm
  have h_le : Nat.ceil ((3 * (d : ℚ)) / 4) ≤ 3 * (d / 4) + (d % 4) := by
    rw [Nat.ceil_le, hd]
    push_cast
    linarith
  apply le_antisymm h_le
  by_cases h0 : 3 * (d / 4) + (d % 4) = 0
  · rw [h0]
    exact Nat.zero_le _
  · have h1 : 1 ≤ 3 * (d / 4) + (d % 4) := by omega
    have h_mod : ((d % 4 : ℕ) : ℚ) < 4 := by
      exact_mod_cast Nat.mod_lt d (by decide)
    have h_lt : (((3 * (d / 4) + (d % 4) - 1 : ℕ) : ℚ)) < (3 * (d : ℚ)) / 4 := by
      rw [Nat.cast_sub h1, hd]
      push_cast
      linarith
    have h_ceil : 3 * (d / 4) + (d % 4) - 1 < Nat.ceil ((3 * (d : ℚ)) / 4) :=
      Nat.lt_ceil.mpr h_lt
    omega
