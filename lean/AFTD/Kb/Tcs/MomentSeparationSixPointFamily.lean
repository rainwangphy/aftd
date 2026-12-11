import AFTD.Prelude

/-!
# moment_separation_six_point_family

Topic: combinatorics   Node: 0a77d48ba280

Provenance: helper lemma. serves moment_separation_constant_ge_sqrt_six (OP-3201): six-point ideal solutions ±(x, y, x+y) coming from two representations of one integer by x^2+xy+y^2, here (x, 2x+14) and (x+10, 2x+6) with x = n+5, translated to start at 0

For every natural number n, the sets A = {2, n+7, 2n+26, 4n+36, 5n+55, 6n+60} and B = {0, n+15, 2n+16, 4n+46, 5n+47, 6n+62} are distinct (n+1)-separated subsets of {0,...,6n+62} whose power sums agree for every exponent j < 6.
-/

theorem moment_separation_six_point_family (n : ℕ) :
    let A : Finset ℕ := {2, n + 7, 2 * n + 26, 4 * n + 36, 5 * n + 55, 6 * n + 60}
    let B : Finset ℕ := {0, n + 15, 2 * n + 16, 4 * n + 46, 5 * n + 47, 6 * n + 62}
    A ⊆ Finset.range (6 * n + 62 + 1) ∧ B ⊆ Finset.range (6 * n + 62 + 1) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → x + (n + 1) ≤ y) ∧
    (∀ x ∈ B, ∀ y ∈ B, x < y → x + (n + 1) ≤ y) ∧ A ≠ B ∧
    ∀ j < 6, ∑ a ∈ A, a ^ j = ∑ b ∈ B, b ^ j := by
  intro A B
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  · intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range]
    omega
  · intro x hx y hy hxy
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  · intro x hx y hy hxy
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    omega
  · intro h
    have h0 : (0 : ℕ) ∈ A := by rw [h]; simp [B]
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at h0
    omega
  · intro j hj
    have e1 : ∑ a ∈ A, a ^ j = 2 ^ j + ((n + 7) ^ j + ((2 * n + 26) ^ j + ((4 * n + 36) ^ j +
        ((5 * n + 55) ^ j + (6 * n + 60) ^ j)))) := by
      simp only [A]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
      all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    have e2 : ∑ b ∈ B, b ^ j = 0 ^ j + ((n + 15) ^ j + ((2 * n + 16) ^ j + ((4 * n + 46) ^ j +
        ((5 * n + 47) ^ j + (6 * n + 62) ^ j)))) := by
      simp only [B]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
        Finset.sum_insert, Finset.sum_singleton]
      all_goals (simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    rw [e1, e2]
    interval_cases j <;> ring
