import AFTD.Prelude
import AFTD.Kb.Tcs.IsTriangularNorm
import AFTD.Kb.Tcs.HasVanishingTripleProducts

/-!
# triangular_norm_vanishing_triple_count

Topic: combinatorics   Node: 5ad7725ed153

Provenance: formalization of a published result. Source: arXiv:2612.01228, Theorem 2.1

The number of triangular norms on an n-element chain Fin n with vanishing triple products below the identity, defined as 0 for n = 0, and as the cardinality of the subtype of triangular norms on Fin (m + 1) satisfying has_vanishing_triple_products m T for n = m + 1.
-/

/-- The number of triangular norms on Fin n with vanishing triple products below the identity. -/
noncomputable def triangular_norm_vanishing_triple_count : ℕ → ℕ
| 0 => 0
| m + 1 => by
    classical
    exact Fintype.card {T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) //
      is_triangular_norm m T ∧ has_vanishing_triple_products m T}
