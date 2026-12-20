import AFTD.Prelude
import AFTD.Kb.NumberTheory.CrossNumber

/-!
# cross_number_invariant

Topic: elementary_number_theory   Node: fb91366010c4

Provenance: formalization of a published result. Source: arXiv:2612.28011, Section 1, line 147

For an additive commutative group G, the cross number one invariant T(G) is the infimum in ℕ of all positive integers t such that every multiset S over G of cardinality t has a submultiset U ≤ S with sum zero and cross number one.
-/

/-- The cross number one invariant T(G) is the smallest positive integer t such that every sequence over G of length t has a zero-sum subsequence with cross number one. -/
noncomputable def cross_number_invariant (G : Type*) [AddCommGroup G] : ℕ := sInf {t : ℕ | 0 < t ∧ ∀ S : Multiset G, S.card = t → ∃ U ≤ S, U.sum = 0 ∧ cross_number U = 1}
