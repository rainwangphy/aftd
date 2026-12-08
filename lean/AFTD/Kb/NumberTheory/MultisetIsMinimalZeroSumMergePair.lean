import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.MinimalZeroSumMergePair

/-!
# multiset_is_minimal_zero_sum_merge_pair

Topic: elementary_number_theory   Node: 1a30d3e68c5b

Provenance: helper lemma. Routine supporting construction for OP-197 following arXiv:2610.16562 Section2 and Corollary2. Minimality of the displayed S(m) is already checked inside the existing lower-bound proof. These helpers neither prove the upper bound nor claim a research advance.

Replacing two selected terms a and b of a minimal zero-sum multiset by the single term a+b preserves minimal zero-sum status. The two terms may have the same value.
-/

theorem multiset_is_minimal_zero_sum_merge_pair {G : Type*} [AddCommMonoid G]
    (s : Multiset G) (a b : G)
    (h : multiset_is_minimal_zero_sum (a ::ₘ b ::ₘ s)) :
    multiset_is_minimal_zero_sum ((a+b) ::ₘ s) := by exact minimal_zero_sum_merge_pair a b s h
