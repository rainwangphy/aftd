import AFTD.Prelude
import AFTD.Kb.Tcs.HolyGraphs

/-!
# holyGraphCount

Topic: combinatorics   Node: 7578098fe534

Provenance: formalization of a published result. Source: arXiv:2612.12109 Proposition 5

For a natural number n, holyGraphCount n is defined as the cardinality (holyGraphs n).card.
-/

/-- The number of holy graphs on Fin n. -/
noncomputable def holyGraphCount (n : ℕ) : ℕ := (holyGraphs n).card
