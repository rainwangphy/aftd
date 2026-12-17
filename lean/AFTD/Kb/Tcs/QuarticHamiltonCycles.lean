import AFTD.Prelude

/-!
# quarticHamiltonCycles

Topic: graphs   Node: 78f5ccd26131

Provenance: formalization of a published result. Source: arXiv:2601.01234

The set C of undirected Hamilton cycles of G whose edge complements in G are also Hamilton cycles, forming a 2-factor decomposition into two Hamilton cycles.
-/

open scoped Classical in
attribute [local instance] Classical.propDecidable in
/-- The set C of undirected Hamilton cycles of G whose edge complement in G is also a Hamilton cycle. -/
noncomputable def quarticHamiltonCycles {I : Type*} [Fintype I] (G : SimpleGraph I) : Set (SimpleGraph I) := {A | A ≤ G ∧ A.Connected ∧ A.IsRegularOfDegree 2 ∧
    ∃ B, Disjoint A B ∧ A ⊔ B = G ∧ B.Connected ∧ B.IsRegularOfDegree 2}
