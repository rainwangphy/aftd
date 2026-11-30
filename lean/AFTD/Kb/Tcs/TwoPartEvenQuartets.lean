import AFTD.Prelude
import AFTD.Kb.Tcs.TwoPartTripleSign

/-!
# two_part_even_quartets

Topic: combinatorics   Node: 89ec5ae6d92d

Provenance: formalization of a published result. Source: scout/2611-32833-even-quartets-and-the-maximum-density-of-a-simplical-3-cocy.md:150

Given m : ℕ and a sign matrix Z : Fin m → Fin m → ℤ, two_part_even_quartets m Z is the collection of 4-element subsets Q ⊆ Sum (Fin m) (Fin m) such that the product over all 3-element subsets T ⊆ Q of two_part_triple_sign m Z T equals 1.
-/

/-- The set of even quartets in the two-part construction. -/
def two_part_even_quartets (m : ℕ) (Z : Fin m → Fin m → ℤ) :
    Finset (Finset (Sum (Fin m) (Fin m))) :=
  ((Finset.univ : Finset (Sum (Fin m) (Fin m))).powersetCard 4).filter
    (fun Q => (∏ T ∈ Q.powersetCard 3, two_part_triple_sign m Z T) = 1)
