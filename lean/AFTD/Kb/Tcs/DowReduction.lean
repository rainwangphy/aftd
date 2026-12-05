import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternOccurrence
import AFTD.Kb.Tcs.DowPatternOccurrenceReduce

/-!
# dow_reduction

Topic: combinatorics   Node: cbec10ed3e6a

Provenance: formalization of a published result. Source: arXiv:2612.00880 Section 2

A word w reduces to w' in one step if there exists a repeat or return pattern occurrence in w whose reduction produces w'.
-/

/-- One-step reduction relation: w reduces to w' by deleting both occurrences of a repeat or return pattern. -/
def dow_reduction {α : Type*} (w w' : List α) : Prop := ∃ occ : DowPatternOccurrence w, dow_pattern_occurrence_reduce occ = w'
