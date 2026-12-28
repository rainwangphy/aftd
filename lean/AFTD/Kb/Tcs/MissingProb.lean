import AFTD.Prelude
import AFTD.Kb.Tcs.AvgOverOrderings
import AFTD.Kb.Tcs.PartialSumsSet

/-!
# missing_prob

Topic: combinatorics   Node: c4172bdaa51f

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite abelian group G and a target element x ∈ G, the probability that x is missed by all nonempty partial sums of a uniformly random ordering of G (computed as the uniform average over orderings of the indicator that x is not a nonempty partial sum).
-/

/-- Probability a fixed target is missed by all partial sums of a random ordering. -/
def missing_prob (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (x : G) : ℚ := avg_over_orderings G (fun π => if x ∈ partial_sums_set G π then (0 : ℚ) else 1)
