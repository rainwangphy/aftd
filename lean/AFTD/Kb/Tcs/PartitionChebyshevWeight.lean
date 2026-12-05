import AFTD.Prelude

/-!
# partition_chebyshev_weight

Topic: combinatorics   Node: 667d2fcea08a

Provenance: formalization of a published result. Source: arXiv:2612.01900 Lemma 2.1

The polynomial C_j(β) = ∑_{r=0}^j Nat.choose(j+r, 2r) * β^r in ℤ[β], arising from the specialization of the j-th Chebyshev polynomial of the third kind.
-/

/-- Weight polynomial C_j(β) = ∑_{r=0}^j Nat.choose(j+r, 2r) β^r. -/
noncomputable def partition_chebyshev_weight (j : ℕ) : Polynomial ℤ := ∑ r ∈ Finset.range (j + 1), Polynomial.C (Nat.choose (j + r) (2 * r) : ℤ) * Polynomial.X ^ r
