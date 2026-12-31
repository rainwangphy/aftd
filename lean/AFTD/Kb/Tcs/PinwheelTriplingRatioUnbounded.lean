import AFTD.Prelude

/-!
# pinwheel_tripling_ratio_unbounded

Topic: combinatorics   Node: 9f2d1ad45d48

Provenance: helper lemma. step towards pinwheel_critical_horizon_bounded

For every constant C there is r with C * 2^(4+r) ≤ 6 * 3^r, because 6 * 3^r / 2^(4+r) = (3/8) * (3/2)^r grows without bound.
-/

/-- The normalized horizon 6*3^r of a_r, divided by 2^(4+r), is unbounded in r. -/
theorem pinwheel_tripling_ratio_unbounded (C : ℕ) : ∃ r : ℕ, C * 2 ^ (4 + r) ≤ 6 * 3 ^ r := by
  have lower (r : ℕ) : (r+2) * 2^r ≤ 2 * 3^r := by
    induction r with
    | zero => norm_num
    | succ r ih =>
      calc
        (r+1+2) * 2^(r+1) = ((r+1+2) * 2) * 2^r := by ring
        _ ≤ ((r+2) * 3) * 2^r := Nat.mul_le_mul_right _ (by omega)
        _ = (r+2) * 2^r * 3 := by ring
        _ ≤ 2 * 3^r * 3 := Nat.mul_le_mul_right _ ih
        _ = 2 * 3^(r+1) := by ring
  let r := 6*C
  refine ⟨r,?_⟩
  calc
    C * 2^(4+r) = (C*16)*2^r := by rw [pow_add]; ring
    _ ≤ (3*(r+2))*2^r := Nat.mul_le_mul_right _ (by unfold r; omega)
    _ = 3*((r+2)*2^r) := by ring
    _ ≤ 3*(2*3^r) := Nat.mul_le_mul_left _ (lower r)
    _ = 6*3^r := by ring
