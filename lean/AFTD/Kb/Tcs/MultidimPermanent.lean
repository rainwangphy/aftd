import AFTD.Prelude
import AFTD.Kb.Tcs.IsMultidimDiagonal

/-!
# multidim_permanent

Topic: combinatorics   Node: 7f47ece7ba8e

Provenance: formalization of a published result. Source: arXiv:2612.38702 Section 1

The permanent of a d-dimensional matrix A of order n with entries in a commutative semiring R is the sum over all diagonals s of the product of the entries of A indexed by s.
-/

/-- The permanent of a d-dimensional matrix of order n with entries in a commutative semiring R, defined as the sum over all diagonals of the products of the entries on each diagonal. -/
noncomputable def multidim_permanent {d n : ℕ} {R : Type*} [CommSemiring R] (A : (Fin d → Fin n) → R) : R := open Classical in ∑ s ∈ Finset.univ.filter is_multidim_diagonal, ∏ α ∈ s, A α
