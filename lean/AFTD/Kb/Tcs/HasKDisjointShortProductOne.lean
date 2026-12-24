import AFTD.Prelude
import AFTD.Kb.Tcs.IsProductOne

/-!
# has_k_disjoint_short_product_one

Topic: combinatorics   Node: ed986ba9d7f1

Provenance: formalization of a published result. Source: arXiv:2612.37532, Section 1

A sequence S over G contains k pairwise disjoint non-empty product-one subsequences, each of length at most n.
-/

/-- A sequence contains k pairwise disjoint non-empty product-one subsequences each of length at most n. -/
def has_k_disjoint_short_product_one {G : Type*} [Group G] (k n : ℕ) (S : Multiset G) : Prop := ∃ T : Fin k → Multiset G, (∀ i, T i ≠ 0) ∧ (∀ i, (T i).card ≤ n) ∧ (∀ i, is_product_one (T i)) ∧ Finset.univ.sum T ≤ S
