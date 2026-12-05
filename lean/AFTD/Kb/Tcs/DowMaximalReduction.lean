import AFTD.Prelude
import AFTD.Kb.Tcs.DowPatternOccurrence
import AFTD.Kb.Tcs.DowPatternOccurrenceReduce
import AFTD.Kb.Tcs.DowPatternOccurrenceIsMaximal

/-!
# dow_maximal_reduction

Topic: combinatorics   Node: 77072a653ee9

Provenance: formalization of a published result. Source: arXiv:2612.00880 Definition 2.2

A word w reduces to w' by a single maximal reduction if there exists a maximal repeat or return pattern occurrence in w whose reduction produces w'.
-/

/-- One-step maximal reduction relation: w reduces to w' by a maximal pattern occurrence. -/
def dow_maximal_reduction {α : Type*} (w w' : List α) : Prop := ∃ occ : DowPatternOccurrence w, dow_pattern_occurrence_is_maximal occ ∧ dow_pattern_occurrence_reduce occ = w'
