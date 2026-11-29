import AFTD.Prelude

/-!
# arrival_nat_ceil_of_dist_lt_one

Topic: algorithms   Node: 14dce7e258e9

Provenance: helper lemma. folklore

For any natural number u and real number x such that x ≤ u and (u : ℝ) - x < 1, u equals Nat.ceil x.
-/

/-- An integer u with x <= u and u - x < 1 equals the ceiling of x. -/
theorem arrival_nat_ceil_of_dist_lt_one (u : ℕ) (x : ℝ) (h1 : x ≤ u) (h2 : (u : ℝ) - x < 1) :
    u = Nat.ceil x := by
  rcases Nat.eq_zero_or_pos u with hu | hu
  · subst hu
    have hx0 : x ≤ 0 := by simpa using h1
    have hc0 : Nat.ceil x ≤ 0 := by
      rw [Nat.ceil_le]; simpa using hx0
    have hcge : 0 ≤ Nat.ceil x := Nat.zero_le _
    have hzero : Nat.ceil x = 0 := le_antisymm hc0 hcge
    simp [hzero]
  · have hle : Nat.ceil x ≤ u := by
      rw [Nat.ceil_le]; exact h1
    have hlt : (u : ℝ) - 1 < x := by linarith
    have hcast : ((u - 1 : ℕ) : ℝ) = (u : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hu))]
      norm_num
    have hlt' : ((u - 1 : ℕ) : ℝ) < x := by rw [hcast]; exact hlt
    have hge : u ≤ Nat.ceil x := by
      have h1' : u - 1 < Nat.ceil x := (Nat.lt_ceil).mpr hlt'
      omega
    omega
