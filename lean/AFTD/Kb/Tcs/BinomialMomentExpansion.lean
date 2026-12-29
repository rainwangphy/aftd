import AFTD.Prelude
import AFTD.Kb.Tcs.BinomialExpansionPowSubOneOfLe

/-!
# binomial_moment_expansion

Topic: quantum   Node: 18d29eed6c17

Provenance: helper lemma. folklore

For any real number c and any natural number m, (1 + c)^m - 1 equals the sum over k from 1 to m of (Nat.choose m k : ℝ) * c^k.
-/

open scoped BigOperators in
/-- Binomial expansion of (1 + c)^m - 1 as a sum over k from 1 to m. -/
lemma binomial_moment_expansion (c : ℝ) (m : ℕ) :
    (1 + c) ^ m - 1 = ∑ k ∈ Finset.Ico 1 (m + 1), (m.choose k : ℝ) * c ^ k := by first | exact binomial_expansion_pow_sub_one_of_le | (apply binomial_expansion_pow_sub_one_of_le <;> assumption) | (apply binomial_expansion_pow_sub_one_of_le <;> simp_all) | simpa using binomial_expansion_pow_sub_one_of_le
