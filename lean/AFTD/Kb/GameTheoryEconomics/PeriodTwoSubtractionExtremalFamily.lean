import AFTD.Prelude

/-!
# period_two_subtraction_extremal_family

Topic: combinatorial_games   Node: cb6ddcb75429

Provenance: formalization of a published result. Source: knowledgebase OP-3062

For a natural number k : ℕ, period_two_subtraction_extremal_family k is the finite set of natural numbers (Finset ℕ) given by A ∪ B ∪ B2, where A is the image of Finset.range k under fun j => 3 + 4 * j, B is the image of Finset.range k under fun j => 4 * k + 1 + (4 * k + 2) * j, and B2 is the image of B under fun x => x + 2.
-/

/-- Three-block candidate asymptotically extremal subtraction move set family parameterized by k. -/
def period_two_subtraction_extremal_family (k : ℕ) : Finset ℕ := let A := (Finset.range k).image (fun j => 3 + 4 * j)
  let B := (Finset.range k).image (fun j => 4 * k + 1 + (4 * k + 2) * j)
  let B2 := B.image (fun x => x + 2)
  A ∪ B ∪ B2
