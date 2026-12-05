import AFTD.Prelude
import AFTD.Kb.Tcs.DowIsReductionSequence
import AFTD.Kb.Tcs.DowMaximalReduction

/-!
# dow_is_maximal_reduction_sequence

Topic: combinatorics   Node: 10ec2d4c2f81

Provenance: formalization of a published result. Source: arXiv:2612.00880 Definition 2.3

A reduction sequence seq of a word w is a maximal reduction sequence if every reduction step in seq is a maximal reduction.
-/

/-- A maximal reduction sequence is a reduction sequence in which every reduction is maximal. -/
def dow_is_maximal_reduction_sequence {α : Type*} (w : List α) (seq : List (List α)) : Prop := dow_is_reduction_sequence w seq ∧ List.IsChain dow_maximal_reduction seq
