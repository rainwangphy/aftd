import AFTD.Prelude

/-!
# has_vanishing_triple_products

Topic: combinatorics   Node: f1b4d8c0263c

Provenance: formalization of a published result. Source: arXiv:2612.01228, Theorem 2.1

A binary operation T on Fin (m + 1) has vanishing triple products below the identity if T (T x y) z = 0 for all elements x, y, z < Fin.last m.
-/

/-- Predicate that every product of three elements below the identity in Fin (m + 1) vanishes. -/
def has_vanishing_triple_products (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1)) : Prop :=
  ∀ x y z : Fin (m + 1), x < Fin.last m → y < Fin.last m → z < Fin.last m → T (T x y) z = 0
