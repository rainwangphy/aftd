import AFTD.Prelude

/-!
# multidim_diagonals

Topic: combinatorics   Node: e3a542e2e633

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1 line 86-90

The finset multidim_diagonals d n of all diagonals in a d-dimensional matrix of order n is the Finset of all subsets p : Finset (Fin d → Fin n) of cardinality n such that for any two distinct elements α, β ∈ p and every coordinate k : Fin d, α k ≠ β k.
-/

/-- The finset of all diagonals in a d-dimensional matrix of order n. -/
noncomputable def multidim_diagonals (d n : ℕ) : Finset (Finset (Fin d → Fin n)) := open Classical in (Finset.univ : Finset (Finset (Fin d → Fin n))).filter (fun p => p.card = n ∧ ∀ α ∈ p, ∀ β ∈ p, α ≠ β → ∀ k : Fin d, α k ≠ β k)
