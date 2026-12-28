import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# partial_sums_set

Topic: combinatorics   Node: 501b0720f85a

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite additive abelian group G and an ordering (bijection) π : Fin |G| ≃ G, the set of nonempty prefix sums ∑_{j ≤ k} π j for k ∈ Fin |G|.
-/

/-- The Finset of nonempty partial sums of an ordering of the elements of G. -/
def partial_sums_set (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : Fin (Fintype.card G) ≃ G) : Finset G := Finset.image (fun k : Fin (Fintype.card G) => ∑ j ∈ Finset.Iic k, π j) Finset.univ
