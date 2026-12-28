import AFTD.Prelude
import AFTD.Kb.Tcs.VarianceDistinctPartialSums

/-!
# op_4224_linear_variance_implies_subquadratic

Topic: combinatorics   Node: 92df271d4a65

Provenance: helper lemma. arXiv:2612.33544: On Lev's conjecture on random partial sums in finite abelian groups

If there exists a real constant C > 0 such that the variance of the number of distinct partial sums is at most C * |G| for every finite additive abelian group G (with decidable equality), then for every real number ε > 0, there exists a natural number n₀ such that for every finite additive abelian group G (with decidable equality) of cardinality at least n₀, the variance satisfies variance_distinct_partial_sums G ≤ ε * |G|².
-/

/-- A uniform linear bound O(n) on the variance of distinct partial sums implies the subquadratic bound o(n^2). -/
theorem op_4224_linear_variance_implies_subquadratic
    (h : ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      (variance_distinct_partial_sums G : ℝ) ≤ C * (Fintype.card G : ℝ)) :
    ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G],
      n₀ ≤ Fintype.card G → (variance_distinct_partial_sums G : ℝ) ≤ ε * (Fintype.card G : ℝ) ^ 2 := by
  rcases h with ⟨C, hCpos, hC⟩
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (C / ε)
  refine ⟨n₀, ?_⟩
  intro G _ _ _ hcard
  have hCG : (variance_distinct_partial_sums G : ℝ) ≤ C * (Fintype.card G : ℝ) := hC G
  have hCε : C ≤ ε * (n₀ : ℝ) := by
    have h1 : C < (n₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hn₀
    nlinarith
  have hcardreal : (n₀ : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast hcard
  have hNnonneg : 0 ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  have hC_le : C ≤ ε * (Fintype.card G : ℝ) := by nlinarith
  calc
    (variance_distinct_partial_sums G : ℝ) ≤ C * (Fintype.card G : ℝ) := hCG
    _ ≤ (ε * (Fintype.card G : ℝ)) * (Fintype.card G : ℝ) := by nlinarith
    _ = ε * (Fintype.card G : ℝ) ^ 2 := by ring
