import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsWeightedUncovered

/-!
# is_weighted_uncovered_singleton

Topic: social_choice   Node: 9b0cc074e350

Provenance: helper lemma. arXiv:2611.30683, Section 4, Theorem 4.3 proof

For any finite type of voters V, any type of candidates C, any preference profile prof : V → LinearOrder C assigning each voter a linear order on C, any real parameter lam : ℝ, and any candidate c : C, the predicate is_weighted_uncovered prof lam {c} c holds for the singleton candidate finset {c} : Finset C.
-/

/-- A single candidate c in a singleton candidate set {c} is trivially in the lambda-weighted uncovered set. -/
theorem is_weighted_uncovered_singleton {V C : Type*} [Fintype V]
    (prof : V → LinearOrder C) (lam : ℝ) (c : C) :
    is_weighted_uncovered prof lam {c} c := by
  simp [is_weighted_uncovered]
