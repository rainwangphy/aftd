import AFTD.Prelude
import AFTD.Kb.Tcs.PartialSumsSet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# proper_partial_sums_set

Topic: combinatorics   Node: 95207aba378d

Provenance: helper lemma. step towards op_4224_variance_distinct_partial_sums_subquadratic

For a finite additive abelian group G and an ordering π : Fin |G| ≃ G, the set of proper partial sums: all prefix sums ∑_{j ≤ k} π j with k + 1 < |G| (so the deterministic total sum is excluded).
-/

/-- Proper (non-total) prefix sums of an ordering of G. -/
def proper_partial_sums_set (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (π : Fin (Fintype.card G) ≃ G) : Finset G := Finset.image (fun k : Fin (Fintype.card G) => ∑ j ∈ Finset.Iic k, π j)
    (Finset.univ.filter (fun k : Fin (Fintype.card G) => k.val + 1 < Fintype.card G))
