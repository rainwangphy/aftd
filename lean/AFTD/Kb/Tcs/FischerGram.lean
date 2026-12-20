import AFTD.Prelude
import AFTD.Kb.Tcs.FischerInner

/-!
# fischer_gram

Topic: combinatorics   Node: 43c2ec98a78b

Provenance: formalization of a published result. Source: arXiv:2612.27459 Section 2.1

The Gram matrix of a collection of polynomials (p_i) is the matrix whose (i, j) entry is the Fischer inner product ⟨p_i, p_j⟩.
-/

/-- The Gram matrix of a family of polynomials under the Fischer inner product. -/
noncomputable def fischer_gram {d : ℕ} {n : Type*} (v : n → MvPolynomial (Fin d) ℂ) : Matrix n n ℂ := Matrix.of fun i j ↦ fischer_inner (v i) (v j)
