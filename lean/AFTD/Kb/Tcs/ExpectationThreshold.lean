import AFTD.Prelude

/-!
# expectation_threshold

Topic: combinatorics   Node: 085090462210

Provenance: formalization of a published result. Source: arXiv:2612.46441 Section 1.1; Talagrand (2010)

For a finite set X (a Finset) and a family F of subsets of X (a Finset of Finsets), the expectation threshold expectation_threshold X F is the supremum of all real numbers p ∈ [0, 1] such that there exists a family G ⊆ X.powerset covering F (meaning every S ∈ F contains some T ∈ G) with weight ∑_{T ∈ G} p^{|T|} ≤ 1/2.
-/

/-- The expectation threshold q(F) of a set family F over ground set X. -/
noncomputable def expectation_threshold {α : Type*} [DecidableEq α] (X : Finset α) (F : Finset (Finset α)) : ℝ := sSup {p ∈ Set.Icc (0 : ℝ) 1 | ∃ G ⊆ X.powerset, (∀ S ∈ F, ∃ T ∈ G, T ⊆ S) ∧ (∑ T ∈ G, p ^ T.card) ≤ 1 / 2}
