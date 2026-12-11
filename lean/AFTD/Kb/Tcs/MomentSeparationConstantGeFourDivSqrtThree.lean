import AFTD.Prelude
import AFTD.Kb.Tcs.MomentSeparationFourPointFamily
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# moment_separation_constant_ge_four_div_sqrt_three

Topic: combinatorics   Node: 22fb8cb6f537

Provenance: original. Related work: OP-3201, proposed here on arXiv:2612.08169 Lemma 2, which proves the bound with sqrt((N/d) log(2N)); the paper does not ask it. For d = 1 the bound O(sqrt N) is the classical c*sqrt(n) bound on the multiplicity of the zero at 1 of a polynomial with coefficients in {-1,0,1} (Littlewood-type problems on [0,1], Proc. London Math. Soc. 1999). This partial result bounds from below any constant C for which the proposed bound could hold.

Let C be a real number such that for all natural numbers N, d with 1 ≤ d ≤ N and all distinct d-separated sets A, B ⊆ {0,...,N} there is a natural number j with j ≤ C * sqrt(N/d) (N/d the real quotient) and sum_{a in A} a^j ≠ sum_{b in B} b^j. Then C ≥ 4/sqrt(3). Here A and B are finite sets of natural numbers (`Finset ℕ`) contained in {0, ..., N} (`A ⊆ Finset.range (N + 1)`, same for B); a set S is d-separated when for all x, y in S with x < y we have x + d ≤ y; power sums are sums of natural numbers with 0^0 = 1, so the j = 0 sum is the cardinality.
-/

theorem moment_separation_constant_ge_four_div_sqrt_three (C : ℝ)
    (hC : ∀ N d : ℕ, 1 ≤ d → d ≤ N → ∀ A B : Finset ℕ,
      A ⊆ Finset.range (N + 1) → B ⊆ Finset.range (N + 1) →
      (∀ x ∈ A, ∀ y ∈ A, x < y → x + d ≤ y) →
      (∀ x ∈ B, ∀ y ∈ B, x < y → x + d ≤ y) → A ≠ B →
      ∃ j : ℕ, (j : ℝ) ≤ C * Real.sqrt ((N : ℝ) / (d : ℝ)) ∧
        ∑ a ∈ A, a ^ j ≠ ∑ b ∈ B, b ^ j) :
    4 / Real.sqrt 3 ≤ C := by
  -- step 1: for every n, 16 * d ≤ C^2 * N and 0 < C
  have key : ∀ n : ℕ, 0 < C ∧ 16 * (20 * (n:ℝ) ^ 2 + 60 * n + 44) ≤
      C ^ 2 * (60 * (n:ℝ) ^ 2 + 204 * n + 174) := by
    intro n
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := moment_separation_four_point_family n
    obtain ⟨j, hj, hne⟩ := hC (6 * (10 * n ^ 2 + 34 * n + 29)) (20 * n ^ 2 + 60 * n + 44)
      (by omega) (by nlinarith [Nat.zero_le n]) _ _ h1 h2 h3 h4 h5
    have hj4 : 4 ≤ j := by
      by_contra hlt
      exact hne (h6 j (by omega))
    have hj4' : (4 : ℝ) ≤ j := by exact_mod_cast hj4
    set s := Real.sqrt (((6 * (10 * n ^ 2 + 34 * n + 29) : ℕ) : ℝ) /
      ((20 * n ^ 2 + 60 * n + 44 : ℕ) : ℝ)) with hs
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hCs : 4 ≤ C * s := le_trans hj4' hj
    have hCpos : 0 < C := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hs0]
    have hdpos : (0:ℝ) < 20 * (n:ℝ) ^ 2 + 60 * n + 44 := by positivity
    have hss : s ^ 2 = (60 * (n:ℝ) ^ 2 + 204 * n + 174) / (20 * (n:ℝ) ^ 2 + 60 * n + 44) := by
      rw [hs, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    refine ⟨hCpos, ?_⟩
    have h16 : 16 ≤ C ^ 2 * s ^ 2 := by nlinarith
    rw [hss, ← mul_div_assoc, le_div_iff₀ hdpos] at h16
    linarith
  have hCpos := (key 0).1
  have h3 : (0:ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_le_iff₀ h3]
  by_contra hlt
  push Not at hlt
  have hC2 : C ^ 2 * 3 < 16 := by
    have : (C * Real.sqrt 3) ^ 2 < 4 ^ 2 := by
      apply pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at this
    linarith
  set e := 16 - C ^ 2 * 3 with he
  have hepos : 0 < e := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (100 / e)
  have hn' : 100 < e * n := by
    rw [div_lt_iff₀ hepos] at hn; linarith
  have hk := (key n).2
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : (1:ℝ) ≤ n := by
    by_contra h; push Not at h
    have : e ≤ 16 := by have := sq_nonneg C; linarith
    nlinarith
  -- 16*(20n²+60n+44) ≤ C²(60n²+204n+174), C²·3 = 16 - e
  nlinarith [mul_nonneg hn0 hn0, mul_pos hepos (by linarith : (0:ℝ) < n)]
