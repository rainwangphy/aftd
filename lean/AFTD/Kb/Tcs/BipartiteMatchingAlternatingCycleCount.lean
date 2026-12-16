import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteMatchingIsAlternatingCycle

/-!
# bipartite_matching_alternating_cycle_count

Topic: combinatorics   Node: 6a791652f267

Provenance: formalization of a published result. Source: arXiv:2612.20852 Section 2

The number c(P, Q) of alternating cycles in the symmetric difference of P and Q, defined as the cardinality of the subtype of alternating cycles (connected components of degree 2) in (symmDiff P Q).ConnectedComponent.
-/

/-- The number c(P, Q) of alternating cycles in P ∆ Q. -/
noncomputable def bipartite_matching_alternating_cycle_count {U V : Type*} (P Q : SimpleGraph (U ⊕ V)) : ℕ := Nat.card { C : (symmDiff P Q).ConnectedComponent // bipartite_matching_is_alternating_cycle P Q C }
