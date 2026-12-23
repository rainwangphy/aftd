import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# expected_visit_histogram

Topic: combinatorics   Node: 7b08a9e1320d

Provenance: formalization of a published result. Source: arXiv:2612.33544

For a finite additive commutative group G with decidable equality, and natural numbers m and j, the rational number defined as the average over all bijections π from Fin (Fintype.card G) to G of the number of elements x in G that are visited exactly j times as a partial sum ∑_{i ≤ k} π(i) among indices k < m in Fin (Fintype.card G).
-/

/-- Expected number of elements visited exactly j times among S₁,…,Sₘ in a uniform random ordering of G. -/
def expected_visit_histogram (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (m : ℕ) (j : ℕ) : ℚ :=
  (∑ π : Fin (Fintype.card G) ≃ G,
    ((Finset.filter (fun x : G =>
      (Finset.filter (fun k : Fin (Fintype.card G) =>
        k.val < m ∧ (∑ i ∈ Finset.Iic k, π i) = x) Finset.univ).card = j) Finset.univ).card : ℚ)) /
    (Nat.factorial (Fintype.card G) : ℚ)
