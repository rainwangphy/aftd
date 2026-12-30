import AFTD.Prelude

/-!
# pinwheel_ruler_instance

Topic: combinatorics   Node: b9242af64c78

Provenance: formalization of a published result. Source: arXiv:2612.45509 Section 2, Table 1

The ruler instance F_k has k agents indexed by j ∈ Fin k, where agent j has period 2^j + 1.
-/

/-- The ruler instance F_k has k agents with periods 2^j + 1 for j ∈ Fin k. -/
def pinwheel_ruler_instance (k : ℕ) : Fin k → ℕ := fun j => 2 ^ (j : ℕ) + 1
