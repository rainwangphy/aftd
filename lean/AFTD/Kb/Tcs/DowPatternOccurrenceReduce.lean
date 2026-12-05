import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternOccurrence

/-!
# dow_pattern_occurrence_reduce

Topic: combinatorics   Node: 3d15cfa13188

Provenance: formalization of a published result. Source: arXiv:2612.00880 Section 2

The reduction of a word w by a pattern occurrence (u, p, v, q, z) is the concatenated word u ++ v ++ z obtained by deleting both occurrences of the pattern.
-/

/-- The reduced word obtained by deleting both occurrences of the pattern. -/
def dow_pattern_occurrence_reduce {α : Type*} {w : List α} (occ : DowPatternOccurrence w) : List α := occ.u ++ occ.v ++ occ.z
