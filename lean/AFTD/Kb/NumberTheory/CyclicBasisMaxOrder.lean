import AFTD.Prelude

/-!
# cyclic_basis_max_order

Topic: elementary_number_theory   Node: f63b8528e0db

Provenance: formalization of a published result. Source: arXiv:2612.32407 Section 1 -- Lower bounds for cyclic bases of orders two and three

For positive integers d and k, m(d, k) is the largest integer m such that every residue in ℤ/mℤ is a sum of at most d elements of a fixed k-element subset of ℤ/mℤ (with repeated summands allowed and the empty sum representing zero).
-/

/-- The maximum order m(d,k) of a cyclic group Z/mZ possessing a basis of order d of size k. -/
noncomputable def cyclic_basis_max_order (d k : ℕ) : ℕ := sSup {m : ℕ | 0 < m ∧ ∃ A : Finset (ZMod m), A.card = k ∧ ∀ x : ZMod m, ∃ (j : ℕ), j ≤ d ∧ ∃ f : Fin j → ZMod m, (∀ i, f i ∈ A) ∧ ∑ i, f i = x}
