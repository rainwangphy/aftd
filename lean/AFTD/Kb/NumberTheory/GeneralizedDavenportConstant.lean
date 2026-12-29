import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetHasKDisjointZeroSum

/-!
# generalized_davenport_constant

Topic: elementary_number_theory   Node: 7f4d15700039

Provenance: formalization of a published result. Source: arXiv:2612.32250 Section 1

The k-th generalized Davenport constant D_k(G) of an additive commutative monoid G is the least length (an infimum in ℕ∞) such that every multiset of that length or greater contains k pairwise disjoint non-empty zero-sum submultisets.
-/

/-- The k-th generalized Davenport constant D_k(G) of an additive commutative monoid G in ℕ∞. -/
noncomputable def generalized_davenport_constant (k : ℕ) (G : Type*) [AddCommMonoid G] : ℕ∞ :=
  sInf { (l : ℕ∞) | ∀ s : Multiset G, l ≤ (s.card : ℕ∞) → multiset_has_k_disjoint_zero_sum k s }
