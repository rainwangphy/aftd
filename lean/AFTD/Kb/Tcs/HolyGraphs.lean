import AFTD.Prelude
import AFTD.Kb.Tcs.IsHolyGraph

/-!
# holyGraphs

Topic: combinatorics   Node: a9cae25871aa

Provenance: formalization of a published result. Source: arXiv:2612.12109 Section 1

The finite set (Finset) of all simple graphs on Fin n that satisfy IsHolyGraph.
-/

/-- The finset of all holy graphs on Fin n. -/
noncomputable def holyGraphs (n : ℕ) : Finset (SimpleGraph (Fin n)) :=
  open Classical in
  Finset.filter IsHolyGraph Finset.univ
