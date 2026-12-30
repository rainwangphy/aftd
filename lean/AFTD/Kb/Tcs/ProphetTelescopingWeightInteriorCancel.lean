import AFTD.Prelude

/-!
# prophet_telescoping_weight_interior_cancel

Topic: online_algorithms   Node: c457865bd023

Provenance: helper lemma. arXiv:2612.41760 Lemma 2.2

For an integer n ≥ 2, r = 1 - 1/n, and weights β_j = (1/n) * r^(n-j), the interior exponents satisfy n * β_j = (n - 1) * β_{j+1} for all j < n.
-/

/-- Interior weight cancellation: n * β_j = (n - 1) * β_{j+1} for j < n. -/
theorem prophet_telescoping_weight_interior_cancel (n j : ℕ) (hn : 2 ≤ n) (hj : j < n) :
    let r : ℝ := 1 - 1 / (n : ℝ)
    let β : ℕ → ℝ := fun i => (1 / (n : ℝ)) * r ^ (n - i)
    (n : ℝ) * β j = ((n : ℝ) - 1) * β (j + 1) := by
  intro r β
  dsimp [β]
  have hn0 : (n : ℝ) ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h_exp : n - j = (n - (j + 1)) + 1 := by omega
  rw [h_exp, pow_succ]
  have hr : r = ((n : ℝ) - 1) / (n : ℝ) := by
    dsimp [r]
    field_simp
  rw [hr]
  field_simp
