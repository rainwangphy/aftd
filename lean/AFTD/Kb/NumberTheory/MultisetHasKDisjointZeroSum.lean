import AFTD.Prelude

/-!
# multiset_has_k_disjoint_zero_sum

Topic: elementary_number_theory   Node: eb2cf95cd8c7

Provenance: formalization of a published result. Source: arXiv:2612.32250 Section 1

A multiset S over an additive commutative monoid G contains k pairwise disjoint non-empty zero-sum submultisets.
-/

/-- Predicate that a multiset contains k pairwise disjoint non-empty zero-sum submultisets. -/
def multiset_has_k_disjoint_zero_sum {G : Type*} [AddCommMonoid G] (k : ℕ) (S : Multiset G) : Prop :=
  ∃ T : Fin k → Multiset G, (∀ i, T i ≠ 0) ∧ (∀ i, (T i).sum = 0) ∧ Finset.univ.sum T ≤ S
