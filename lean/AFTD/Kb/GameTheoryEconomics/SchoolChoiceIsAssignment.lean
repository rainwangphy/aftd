import AFTD.Prelude

/-!
# school_choice_is_assignment

Topic: matching_markets   Node: a0d22d746a36

Provenance: formalization of a published result. Source: arXiv:2612.47842 Section 2 (Preliminaries)

An assignment μ : I → Option S is valid for school capacities q : S → ℕ if for every school s : S, the number of students assigned to s (the cardinality of the finset of i : I with μ i = some s) is at most q s.
-/

/-- An assignment respects school quotas if each school s is assigned at most q s students. -/
def school_choice_is_assignment {I S : Type*} [Fintype I] [DecidableEq S]
    (q : S → ℕ) (μ : I → Option S) : Prop := ∀ s : S, (Finset.univ.filter (fun i => μ i = some s)).card ≤ q s
