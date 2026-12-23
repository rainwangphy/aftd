import AFTD.Prelude

/-!
# asymptotic_basis_order

Topic: elementary_number_theory   Node: 5c6a6ff588f4

Provenance: formalization of a published result. Source: arXiv:2612.32407 Section 1 -- Lower bounds for cyclic bases of orders two and three

For a subset S ⊆ ℕ, ord(S) is the least positive integer r such that every sufficiently large integer is the sum of exactly r members of S, or ∞ if no such r exists.
-/

/-- The exact order ord(S) of an asymptotic basis S ⊆ ℕ, or ⊤ if no such positive order exists. -/
noncomputable def asymptotic_basis_order (S : Set ℕ) : ℕ∞ := sInf ((fun (r : ℕ) => (r : ℕ∞)) '' {r : ℕ | 0 < r ∧ ∃ N, ∀ n ≥ N, ∃ f : Fin r → ℕ, (∀ i, f i ∈ S) ∧ ∑ i, f i = n})
