import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternOccurrence
import AFTD.Kb.Tcs.DowPatternOccurrenceIsContainedIn

/-!
# dow_pattern_occurrence_is_maximal

Topic: combinatorics   Node: 1f1551821e09

Provenance: formalization of a published result. Source: arXiv:2612.00880 Definition 2.2

An occurrence of a repeat or return pattern in a word w is maximal if its two blocks are not contained in the corresponding blocks of any strictly larger repeat or return pattern of w.
-/

/-- An occurrence of a repeat or return pattern is maximal if its two blocks are not contained in a strictly larger repeat or return pattern. -/
def dow_pattern_occurrence_is_maximal {α : Type*} {w : List α} (occ : DowPatternOccurrence w) : Prop := ¬ ∃ occ' : DowPatternOccurrence w, occ.p.length < occ'.p.length ∧ dow_pattern_occurrence_is_contained_in occ occ'
