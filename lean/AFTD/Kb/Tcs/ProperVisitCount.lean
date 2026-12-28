import AFTD.Prelude
import AFTD.Kb.Tcs.ProperPartialSumsSet

/-!
# proper_visit_count

Topic: combinatorics   Node: e9bdc3970ae6

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite abelian group G, an ordering π and a target set D ⊆ G, the number of targets in D that are hit by some proper partial sum of π.
-/

/-- Number of elements of D visited by proper partial sums of π. -/
def proper_visit_count (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : Fin (Fintype.card G) ≃ G) (D : Finset G) : ℕ := (D.filter (fun x => x ∈ proper_partial_sums_set G π)).card
