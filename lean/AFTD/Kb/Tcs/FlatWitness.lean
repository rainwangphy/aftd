import AFTD.Prelude

/-!
# flat_witness

Topic: cryptography   Node: 2fae9308e2c3

Provenance: formalization of a published result. Source: arXiv:2612.07480, Section 2

Given implicit dimensions n and m, a function F : (Fin n → ZMod 2) → (Fin m → ZMod 2), and a subset S : Set (Fin n → ZMod 2), flat_witness F S is the sum of F x over x in S.toFinite.toFinset.
-/

/-- The witness of a subset S with respect to F, defined as the sum of F(x) over all x in S.toFinite.toFinset. -/
noncomputable def flat_witness {n m : ℕ} (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (S : Set (Fin n → ZMod 2)) : Fin m → ZMod 2 := ∑ x ∈ S.toFinite.toFinset, F x
