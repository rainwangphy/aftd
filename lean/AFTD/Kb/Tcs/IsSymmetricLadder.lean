import AFTD.Prelude

/-!
# is_symmetric_ladder

Topic: learning   Node: 4bf40f794449

Provenance: formalization of a published result. Source: arXiv:2612.17912 Definition 2.8(1)

A pair of sequences u : Fin n → U and b : Fin (n + 1) → V is a symmetric n-ladder for a relation E : U → V → Prop if for all i : Fin n and j : Fin (n + 1), E (u i) (b j) holds if and only if (i : ℕ) < (j : ℕ).
-/

/-- A pair of sequences u : Fin n → U and b : Fin (n + 1) → V is a symmetric n-ladder for a relation E : U → V → Prop. -/
def is_symmetric_ladder {U V : Type*} (E : U → V → Prop) {n : ℕ}
    (u : Fin n → U) (b : Fin (n + 1) → V) : Prop := ∀ (i : Fin n) (j : Fin (n + 1)), E (u i) (b j) ↔ (i : ℕ) < (j : ℕ)
