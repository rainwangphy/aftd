import AFTD.Prelude
import AFTD.Kb.Tcs.IsTriangularNorm

/-!
# triangular_norm_count

Topic: combinatorics   Node: 25a3841fa162

Provenance: formalization of a published result. Source: arXiv:2612.01228, Section 1

The number of triangular norms on an n-element chain Fin n, defined as 0 for n = 0, and as the cardinality of the subtype of triangular norms on Fin (m + 1) for n = m + 1.
-/

/-- The number of triangular norms on an n-element chain Fin n. -/
noncomputable def triangular_norm_count : ℕ → ℕ
| 0 => 0
| m + 1 => by
    classical
    exact Fintype.card {T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) // is_triangular_norm m T}
