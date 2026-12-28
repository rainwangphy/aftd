import AFTD.Prelude

/-!
# upper_shadow

Topic: combinatorics   Node: 47ac8da9ecd7

Provenance: helper lemma. step towards mms_disjoint_bundles_of_binomial_surplus

The upper shadow at level r of a finite family A of subsets of a finite type α: all r-element subsets of α that contain some member of A.
-/

/-- The upper shadow at level r of a family A: the r-element sets containing some member of A. -/
def upper_shadow {α : Type*} [DecidableEq α] [Fintype α] (r : ℕ) (A : Finset (Finset α)) : Finset (Finset α) := (Finset.univ : Finset (Finset α)).filter (fun T => T.card = r ∧ ∃ S ∈ A, S ⊆ T)
