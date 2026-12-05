import AFTD.Prelude
import AFTD.Kb.Tcs.DowReduction

/-!
# dow_is_reduction_sequence

Topic: combinatorics   Node: e9909483db7f

Provenance: formalization of a published result. Source: arXiv:2612.00880 Section 2

A list of words seq is a reduction sequence of w to the empty word if seq begins with w, ends with the empty word, and each adjacent pair in seq is a single reduction step.
-/

/-- A reduction sequence of w is a sequence of words starting at w and ending at [] with each step a reduction. -/
def dow_is_reduction_sequence {α : Type*} (w : List α) (seq : List (List α)) : Prop := seq.head? = some w ∧ seq.getLast? = some [] ∧ List.IsChain dow_reduction seq
