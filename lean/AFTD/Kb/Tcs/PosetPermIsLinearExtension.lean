import AFTD.Prelude

/-!
# poset_perm_is_linear_extension

Topic: combinatorics   Node: d43bb622f654

Provenance: formalization of a published result. Source: scout/2612-29035-serendipitous-posets-with-small-balance-constants.md:111

A permutation σ of Fin n is a linear extension of a relation le if le a b implies σ a ≤ σ b.
-/

/-- Predicate that a permutation represents a linear extension of a relation. -/
def poset_perm_is_linear_extension {n : ℕ} (le : Fin n → Fin n → Prop) (σ : Equiv.Perm (Fin n)) : Prop := ∀ a b : Fin n, le a b → σ a ≤ σ b
