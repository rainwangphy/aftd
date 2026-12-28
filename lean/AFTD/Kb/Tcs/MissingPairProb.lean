import AFTD.Prelude
import AFTD.Kb.Tcs.AvgOverOrderings
import AFTD.Kb.Tcs.PartialSumsSet

/-!
# missing_pair_prob

Topic: combinatorics   Node: b83de8097e68

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite abelian group G and two targets x, y ∈ G, the probability that both x and y are missed by all nonempty partial sums of a uniformly random ordering of G.
-/

/-- Probability that two fixed targets are both missed by a random ordering. -/
def missing_pair_prob (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (x y : G) : ℚ := avg_over_orderings G (fun π =>
    (if x ∈ partial_sums_set G π then (0 : ℚ) else 1) *
      (if y ∈ partial_sums_set G π then (0 : ℚ) else 1))
