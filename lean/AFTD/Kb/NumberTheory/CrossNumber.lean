import AFTD.Prelude

/-!
# cross_number

Topic: elementary_number_theory   Node: c2caaa5b4f3d

Provenance: formalization of a published result. Source: arXiv:2612.28011, Section 1, line 133

For an additive commutative group G and a multiset S of elements of G, the cross number of S is the sum over all elements g in S of 1 / addOrderOf(g) as a rational number.
-/

/-- The cross number k(S) of a multiset S in an additive commutative group G is the sum of reciprocal orders of its elements. -/
noncomputable def cross_number {G : Type*} [AddCommGroup G] (S : Multiset G) : ℚ := (S.map (fun g => (1 : ℚ) / (addOrderOf g : ℚ))).sum
