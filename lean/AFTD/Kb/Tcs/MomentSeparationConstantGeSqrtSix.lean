import AFTD.Prelude
import AFTD.Kb.Tcs.MomentSeparationSixPointFamily

/-!
# moment_separation_constant_ge_sqrt_six

Topic: combinatorics   Node: 7eb2acddb2ac

Provenance: original. Related work: OP-3201, proposed here on arXiv:2612.08169 Lemma 2 (which proves the bound with sqrt((N/d) log(2N))); the paper does not ask it. Sharpens moment_separation_constant_ge_four_div_sqrt_three: any constant C for which the proposed bound holds is at least sqrt 6.

Let C be a real number such that for all natural numbers N, d with 1 ≤ d ≤ N and all distinct d-separated sets A, B ⊆ {0,...,N} there is a natural number j with j ≤ C * sqrt(N/d) (N/d the real quotient) and sum_{a in A} a^j ≠ sum_{b in B} b^j. Then C ≥ sqrt(6). Here A and B are finite sets of natural numbers (`Finset ℕ`) contained in {0, ..., N} (`A ⊆ Finset.range (N + 1)`, same for B); a set S is d-separated when for all x, y in S with x < y we have x + d ≤ y; power sums are sums of natural numbers with 0^0 = 1, so the j = 0 sum is the cardinality.
-/

theorem moment_separation_constant_ge_sqrt_six (C : ℝ)
    (hC : ∀ N d : ℕ, 1 ≤ d → d ≤ N → ∀ A B : Finset ℕ,
      A ⊆ Finset.range (N + 1) → B ⊆ Finset.range (N + 1) →
      (∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) →
      (∀ x ∈ B, ∀ y ∈ B, x < y → x + d ≤ y) → A ≠ B →
      ∃ j : ℕ, (j : ℝ) ≤ C * Real.sqrt ((N : ℝ) / (d : ℝ)) ∧
        ∑ a ∈ A, a ^ j ≠ ∑ b ∈ B, b ^ j) :
    Real.sqrt 6 ≤ C := by
  have key : ∀ n : ℕ, 0 < C ∧ 36 * ((n:ℝ) + 1) ≤ C ^ 2 * (6 * (n:ℝ) + 62) := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := moment_separation_six_point_family n
    obtain ⟨j, hj, hne⟩ := hC (6 * n + 62) (n + 1) (by omega) (by omega) _ _ h1 h2 h3 h4 h5
    have hj6 : 6 ≤ j := by
      by_contra hlt
      exact hne (h6 j (by omega))
    have hj6' : (6 : ℝ) ≤ j := by exact_mod_cast hj6
    set s := Real.sqrt (((6 * n + 62 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hCs : 6 ≤ C * s := le_trans hj6' hj
    have hCpos : 0 < C := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hs0]
    have hdpos : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hss : s ^ 2 = (6 * (n:ℝ) + 62) / ((n:ℝ) + 1) := by
      rw [hs, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    refine ⟨hCpos, ?_⟩
    have h36 : 36 ≤ C ^ 2 * s ^ 2 := by nlinarith
    rw [hss, ← mul_div_assoc, le_div_iff₀ hdpos] at h36
    linarith
  have hCpos := (key 0).1
  rw [show C = Real.sqrt (C ^ 2) from (Real.sqrt_sq hCpos.le).symm]
  apply Real.sqrt_le_sqrt
  by_contra hlt
  push Not at hlt
  set e := 6 - C ^ 2 with he
  have hepos : 0 < e := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (100 / e)
  have hn' : 100 < e * n := by
    rw [div_lt_iff₀ hepos] at hn; linarith
  have hk := (key n).2
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hC2 : C ^ 2 = 6 - e := by rw [he]; ring
  rw [hC2] at hk
  nlinarith
