import AFTD.Prelude
import AFTD.Kb.Tcs.IsMultidimPartialDiagonal

/-!
# multidim_partial_permanent

Topic: combinatorics   Node: 1024253b2464

Provenance: formalization of a published result. Source: arXiv:2612.38702, Section 1

The length-ℓ partial permanent per_ℓ(A) of a d-dimensional matrix A of order n is the sum over all partial diagonals s of length ℓ of the product of the entries of A indexed by s.
-/

/-- The length-ℓ partial permanent of a d-dimensional matrix A of order n is the sum over all partial diagonals s of length ℓ of the product of the entries of A indexed by s. -/
noncomputable def multidim_partial_permanent {d n : ℕ} {R : Type*} [CommSemiring R]
    (ℓ : ℕ) (A : (Fin d → Fin n) → R) : R := open Classical in ∑ s ∈ Finset.univ.filter (is_multidim_partial_diagonal ℓ), ∏ α ∈ s, A α
