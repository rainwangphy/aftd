import AFTD.Prelude

/-!
# op4252_transition_in_band

Topic: combinatorics   Node: 4905f52e425f

Provenance: helper lemma. Helper for OP-4252. OP-4252, the proposed subthreshold extension of Hexagon 2612.00434v1, Theorem 1. The preprint gives Fisher optimality for d at least n²+2. The proportional-strength regime of arXiv:2612.00830 differs from the transition here.

For every fixed real c > 0, eventually as natural n grows the dimension d = n²+2−floor(c n) satisfies 4 ≤ n and n² ≤ 2d and d ≤ n²−2.
-/

open Filter

theorem op4252_transition_in_band (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, let d := n^2 + 2 - ⌊c * n⌋₊
                       4 ≤ n ∧ n^2 ≤ 2*d ∧ d ≤ n^2 - 2 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (2*c) (4/c))
  filter_upwards [eventually_ge_atTop K,eventually_ge_atTop (4 : ℕ)] with n hn hn4
  have h : max (2*c) (4/c) ≤ (n : ℝ) := hK.le.trans (by exact_mod_cast hn)
  have low : 4 ≤ ⌊c * n⌋₊ := Nat.le_floor (by
    rw [mul_comm]
    exact_mod_cast (div_le_iff₀ hc).mp (le_of_max_le_right h))
  have high : 2 * ⌊c * n⌋₊ ≤ n^2 := by
    have a := mul_le_mul_of_nonneg_right (le_of_max_le_left h) (Nat.cast_nonneg (α:=ℝ) n)
    have b := Nat.floor_le (show 0 ≤ c*n by positivity)
    have e : 2 * (⌊c*n⌋₊ : ℝ) ≤ (n:ℝ)^2 := by linarith
    exact_mod_cast e
  dsimp only
  omega
