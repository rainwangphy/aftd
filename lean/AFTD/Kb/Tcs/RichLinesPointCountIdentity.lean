import AFTD.Prelude

/-!
# rich_lines_point_count_identity

Topic: combinatorics   Node: e44709e93287

Provenance: helper lemma. arXiv:2612.44130, Equation (3.1)

For every integer n ≥ 2, the identity 1 + (n + 1)(n - 2) + n + 1 = n² holds.
-/

/-- The algebraic identity 1 + (n + 1)(n - 2) + n + 1 = n² giving the cardinality of the point set S. -/
theorem rich_lines_point_count_identity (n : ℕ) (hn : 2 ≤ n) :
    1 + (n + 1) * (n - 2) + n + 1 = n ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_sub_cancel_left]
  ring
