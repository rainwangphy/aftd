import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# expected_distinct_partial_sums

Topic: combinatorics   Node: c7582f86aac0

Provenance: formalization of a published result. Source: arXiv:2612.22191, Section 1

For a finite abelian group G of order n, the expected number of distinct partial sums of a uniformly random ordering of all elements of G, defined as the average over all bijections π : Fin n ≃ G of the number of distinct partial sums.
-/

/-- The expected number of distinct partial sums of a uniformly random permutation of elements of a finite abelian group G. -/
def expected_distinct_partial_sums (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℚ :=
  (∑ π : Fin (Fintype.card G) ≃ G,
    ((Finset.image (fun k : Fin (Fintype.card G) => ∑ j ∈ Finset.Iic k, π j) Finset.univ).card : ℚ)) /
    (Nat.factorial (Fintype.card G) : ℚ)
