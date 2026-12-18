import AFTD.Prelude

/-!
# toroidal_rank

Topic: quantum   Node: 1a07fa675634

Provenance: formalization of a published result. Source: arXiv:2003.14405, Section 5

The toroidal rank of a matrix C is the minimum number of terms N in an expression C = ∑_{j=1}^N p_j u_j u_j† with positive real weights p_j summing to one and all entries of each u_j of modulus one.
-/

open scoped BigOperators in
/-- The toroidal rank of C is the minimum number of terms in a convex decomposition of C into rank-one matrices with unit modulus entries. -/
noncomputable def toroidal_rank {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) : ℕ := sInf {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
    (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧
    (∀ j k, ‖u j k‖ = 1) ∧
    C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))}
