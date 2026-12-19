import AFTD.Prelude

/-!
# cross_number_one_invariant

Topic: elementary_number_theory   Node: d41a2a3a05e8

Provenance: formalization of a published result. Source: arXiv:2612.28011, Section 1

For a finite abelian group G, the invariant T(G) is the smallest positive integer t such that every sequence over G of length t has a zero-sum subsequence of cross number one.
-/

/-- The cross number one invariant T(G) of a finite abelian group G is the smallest integer t such that every sequence over G of length t has a zero-sum subsequence of cross number one. -/
noncomputable def cross_number_one_invariant (G : Type*) [AddCommGroup G] : ℕ := sInf { t : ℕ | ∀ S : Multiset G, S.card = t → ∃ U ≤ S, U.sum = 0 ∧ (U.map (fun x => (1 : ℚ) / (addOrderOf x : ℚ))).sum = 1 }
