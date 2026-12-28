import AFTD.Prelude
import AFTD.Kb.Tcs.ExpectedDistinctPartialSums
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# variance_distinct_partial_sums

Topic: combinatorics   Node: e694404436db

Provenance: original. Related work: arXiv:2612.33544, after Theorem 1

For a finite abelian group G of order n, the variance of the number of distinct partial sums of a uniformly random ordering of all elements of G, defined as the second moment minus the square of the expected number of distinct partial sums.
-/

/-- The variance of the number of distinct partial sums of a uniformly random permutation of a finite abelian group G. -/
def variance_distinct_partial_sums (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G] : ℚ :=
  (∑ π : Fin (Fintype.card G) ≃ G,
    ((Finset.image (fun k : Fin (Fintype.card G) => ∑ j ∈ Finset.Iic k, π j) Finset.univ).card : ℚ) ^ 2) /
    (Nat.factorial (Fintype.card G) : ℚ) -
    (expected_distinct_partial_sums G) ^ 2
