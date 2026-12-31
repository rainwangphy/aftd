import AFTD.Prelude

/-!
# fractional_expectation_threshold

Topic: combinatorics   Node: 3e8eb4850d9d

Provenance: formalization of a published result. Source: arXiv:2612.46441 Section 1.1; Talagrand (2010)

The fractional expectation threshold q_f(F) of a family F of subsets of a finite ground set X is the supremum of all p in [0, 1] for which F has a fractional cover g : 2^X → [0, ∞) with weight ∑_{T ⊆ X} g(T) p^{|T|} ≤ 1/2.
-/

/-- The fractional expectation threshold q_f(F) of a set family F over ground set X. -/
noncomputable def fractional_expectation_threshold {α : Type*} [DecidableEq α] (X : Finset α) (F : Finset (Finset α)) : ℝ := sSup {p ∈ Set.Icc (0 : ℝ) 1 | ∃ g : Finset α → ℝ, (∀ T ∈ X.powerset, 0 ≤ g T) ∧ (∀ S ∈ F, 1 ≤ ∑ T ∈ S.powerset, g T) ∧ (∑ T ∈ X.powerset, g T * p ^ T.card) ≤ 1 / 2}
