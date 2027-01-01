import AFTD.Prelude

/-!
# school_choice_is_valid_assignment

Topic: matching_markets   Node: 24915f230f11

Provenance: formalization of a published result. Source: arXiv:2612.47842 Section 2.1

An assignment of students to schools (with outside option none) is valid if each school s is assigned at most q s students.
-/

/-- An assignment μ : I → Option S is valid for quotas q if no school exceeds its capacity. -/
def school_choice_is_valid_assignment
    {I S : Type*} [Fintype I] [DecidableEq S]
    (q : S → ℕ) (μ : I → Option S) : Prop :=
  ∀ s, (Finset.univ.filter (fun i => μ i = some s)).card ≤ q s
