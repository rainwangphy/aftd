import AFTD.Prelude

/-!
# is_indiscernible_over

Topic: learning   Node: cc240bdde090

Provenance: formalization of a published result. Source: arXiv:2612.17912 Definition 2.10(3)

A sequence b : Fin m → V is indiscernible over a sequence v : Fin n → U for relation E : U → V → Prop if for every i : Fin n and all j, j' : Fin m, E (v i) (b j) ↔ E (v i) (b j').
-/

/-- A sequence b : Fin m → V is indiscernible over a sequence v : Fin n → U if each v i has the same edge relation to all elements of b. -/
def is_indiscernible_over {U V : Type*} (E : U → V → Prop) {n m : ℕ}
    (b : Fin m → V) (v : Fin n → U) : Prop := ∀ (i : Fin n) (j j' : Fin m), E (v i) (b j) ↔ E (v i) (b j')
