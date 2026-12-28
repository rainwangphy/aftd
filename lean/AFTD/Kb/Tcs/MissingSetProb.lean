import AFTD.Prelude
import AFTD.Kb.Tcs.AvgOverOrderings
import AFTD.Kb.Tcs.ProperVisitCount

/-!
# missing_set_prob

Topic: combinatorics   Node: 91a9798d50a3

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite abelian group G and a finite target set D ⊆ G, the probability that no element of D is hit by a proper partial sum of a uniformly random ordering of G.
-/

/-- Probability that a target set is entirely missed by proper partial sums. -/
def missing_set_prob (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] (D : Finset G) : ℚ := avg_over_orderings G (fun π => if proper_visit_count G π D = 0 then (1 : ℚ) else 0)
