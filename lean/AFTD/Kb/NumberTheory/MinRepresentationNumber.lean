import AFTD.Prelude

/-!
# min_representation_number

Topic: elementary_number_theory   Node: 614b5dd25cd0

Provenance: formalization of a published result. Source: arXiv:2612.06900

The minimum representation number $\mu(A, B)$ of two finite subsets $A, B$ of an additive abelian group is the minimum over all $z \in A + B$ of the representation count $|A \cap (z - B)|$, or 0 if $A + B$ is empty.
-/

open scoped Pointwise in
/-- The minimum representation number μ(A, B) = min_{z ∈ A+B} |A ∩ (z - B)|. -/
def min_representation_number {G : Type*} [AddCommGroup G] [DecidableEq G] (A B : Finset G) : ℕ := if h : (A + B).Nonempty then
    ((A + B).image (fun z => (A ∩ ({z} - B)).card)).min' (h.image _)
  else 0
