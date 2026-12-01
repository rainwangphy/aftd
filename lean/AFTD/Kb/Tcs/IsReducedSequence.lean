import AFTD.Prelude
import AFTD.Kb.Tcs.MultisetSumFinset

/-!
# is_reduced_sequence

Topic: combinatorics   Node: 5dd916736991

Provenance: formalization of a published result. Source: arXiv:2611.37002, Section 1 (1.1)

A multiset S over an additive commutative group G is reduced if for every element a in S, the finite set of subsequence sums of S with a removed is a strict subset of the finite set of subsequence sums of S.
-/

/-- A multiset is reduced if removing any element strictly reduces its set of subsequence sums. -/
def is_reduced_sequence {G : Type*} [AddCommGroup G] [DecidableEq G] (S : Multiset G) : Prop := ∀ a ∈ S, multiset_sum_finset (S.erase a) ⊂ multiset_sum_finset S
