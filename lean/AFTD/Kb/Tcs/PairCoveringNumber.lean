import AFTD.Prelude

/-!
# pair_covering_number

Topic: combinatorics   Node: 8884b73ebb37

Provenance: formalization of a published result. Source: arXiv:2612.28217 Infinitely many drops in the mediation number, Section 1.1

The pair covering number C(n, k, 2) is the minimum size of a family of k-element subsets of an n-element set that covers every pair of distinct elements.
-/

/-- The pair covering number C(n, k, 2): minimum size of a family of k-subsets of an n-set covering every pair. -/
noncomputable def pair_covering_number (n k : ℕ) : ℕ := open Classical in sInf { b : ℕ | ∃ B : Finset (Finset (Fin n)), (∀ s ∈ B, s.card = k) ∧
    (∀ u v : Fin n, u ≠ v → ∃ block ∈ B, u ∈ block ∧ v ∈ block) ∧ B.card = b }
