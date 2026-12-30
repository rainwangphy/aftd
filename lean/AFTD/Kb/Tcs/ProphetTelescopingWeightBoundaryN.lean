import AFTD.Prelude

/-!
# prophet_telescoping_weight_boundary_n

Topic: online_algorithms   Node: bffc264bda92

Provenance: helper lemma. arXiv:2612.41760 Lemma 2.2

For an integer n ≥ 2, r = 1 - 1/n, and weights β_j = (1/n) * r^(n-j), the boundary weight at n satisfies n * β_n = 1.
-/

/-- Boundary weight at n: n * β_n = 1. -/
theorem prophet_telescoping_weight_boundary_n (n : ℕ) (hn : 2 ≤ n) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun i => (1 / (n : ℝ)) * r ^ (n - i)
    (n : ℝ) * β n = 1 := by
  dsimp
  have : n - n = 0 := Nat.sub_self n
  rw [this, pow_zero, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact mul_one_div_cancel hn0
