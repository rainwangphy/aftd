import AFTD.Prelude
import AFTD.Kb.Tcs.SumRangeSqAddGe

/-!
# star_search_geometric_sum_k_one

Topic: online_algorithms   Node: cd08890b4a15

Provenance: helper lemma. step towards star_search_tradeoff_conjecture

For k = 1, the exponent j * 2^(1 - 1) equals j, so ∑ j ∈ range m, x^(j * 2^(1 - 1)) = ∑ j ∈ range m, x^j.
-/

/-- For k = 1 random bit, the inner geometric sum in the star search geometric bound simplifies to the standard geometric sum ∑ j < m, x^j. -/
theorem star_search_geometric_sum_k_one (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range m, x^(j * 2^(1 - 1)) = ∑ j ∈ Finset.range m, x^j := by first | exact sum_range_sq_add_ge | (apply sum_range_sq_add_ge <;> assumption) | (apply sum_range_sq_add_ge <;> simp_all) | simpa using sum_range_sq_add_ge
