import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# moment_separation_four_point_family

Topic: combinatorics   Node: 351ccb25d75e

Provenance: helper lemma. serves moment_separation_constant_ge_four_div_sqrt_three (OP-3201): a one-parameter family of ideal size-4 solutions of the equal-power-sums problem that are small perturbations of an arithmetic progression

For every natural number n, put u = 10n^2+34n+29 and d = 20n^2+60n+44. The sets A = {0, 2u, 4u, 6u} and B = {2n+4, 20n^2+62n+48, 40n^2+142n+126, 60n^2+202n+170} are distinct d-separated subsets of {0,...,6u} whose power sums agree for every exponent j < 4.
-/

theorem moment_separation_four_point_family (n : ℕ) :
    let u := 10 * n ^ 2 + 34 * n + 29
    let d := 20 * n ^ 2 + 60 * n + 44
    let A : Finset ℕ := {0, 2 * u, 4 * u, 6 * u}
    let B : Finset ℕ := {2 * n + 4, 20 * n ^ 2 + 62 * n + 48,
      40 * n ^ 2 + 142 * n + 126, 60 * n ^ 2 + 202 * n + 170}
    A ⊆ Finset.range (6 * u + 1) ∧ B ⊆ Finset.range (6 * u + 1) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) ∧
    (∀ x ∈ B, ∀ y ∈ B, x < y → x + d ≤ y) ∧ A ≠ B ∧
    ∀ j < 4, ∑ a ∈ A, a ^ j = ∑ b ∈ B, b ^ j := by
  intro u d A B
  have hqn : n ≤ n ^ 2 := by nlinarith [Nat.zero_le n]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range, u] at hx ⊢
    omega
  · intro x hx
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_range, u] at hx ⊢
    omega
  · intro x hx y hy hxy
    simp only [A, Finset.mem_insert, Finset.mem_singleton, u] at hx hy
    simp only [d]
    omega
  · intro x hx y hy hxy
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hx hy
    simp only [d]
    omega
  · intro h
    have : (0 : ℕ) ∈ B := by rw [← h]; simp [A]
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at this
    omega
  · intro j hj
    have e1 : ∑ a ∈ A, a ^ j = 0 ^ j + ((2 * u) ^ j + ((4 * u) ^ j + (6 * u) ^ j)) := by
      simp only [A]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [Finset.mem_singleton, u]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, u]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, u]; omega
    have e2 : ∑ b ∈ B, b ^ j = (2 * n + 4) ^ j + ((20 * n ^ 2 + 62 * n + 48) ^ j +
        ((40 * n ^ 2 + 142 * n + 126) ^ j + (60 * n ^ 2 + 202 * n + 170) ^ j)) := by
      simp only [B]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp only [Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    rw [e1, e2]
    simp only [u]
    interval_cases j <;> ring
