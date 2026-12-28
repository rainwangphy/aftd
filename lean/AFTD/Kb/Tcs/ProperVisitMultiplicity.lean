import AFTD.Prelude
import AFTD.Kb.Tcs.ProperPartialSumsSet
import AFTD.Kb.Tcs.ProperVisitCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# proper_visit_multiplicity

Topic: combinatorics   Node: 33f6d3aa233c

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite abelian group G, an ordering π and a target set D ⊆ G, the number of proper prefix indices k < |G|−1 whose prefix sum ∑_{j ≤ k} π j lies in D (counted with multiplicity, not distinct values).
-/

/-- Number of proper prefix times at which the partial sum lies in D. -/
def proper_visit_multiplicity (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : Fin (Fintype.card G) ≃ G) (D : Finset G) : ℕ := ((Finset.univ : Finset (Fin (Fintype.card G))).filter
    (fun k => k.val + 1 < Fintype.card G ∧ (∑ j ∈ Finset.Iic k, π j) ∈ D)).card
