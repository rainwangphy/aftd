import AFTD.Prelude

/-!
# is_valid_update_sequence

Topic: approximation   Node: ea886a335ba8

Provenance: formalization of a published result. Source: arXiv:2612.11343 Section 2.1

For an arbitrary type V with decidable equality and a natural number U, a sequence of active vertex sets V_t : Fin (U + 1) → Finset V over U updates is a valid dynamic update sequence if V_t 0 = ∅ and for every step t : Fin U, either there exists x : V not in V_t t.castSucc such that V_t t.succ = insert x (V_t t.castSucc), or there exists x : V in V_t t.castSucc such that V_t t.succ = (V_t t.castSucc).erase x.
-/

/-- A valid sequence of vertex insertions and deletions starting from an empty vertex set. -/
def is_valid_update_sequence {V : Type*} [DecidableEq V] {U : ℕ}
    (V_t : Fin (U + 1) → Finset V) : Prop :=
  V_t 0 = ∅ ∧
  ∀ t : Fin U,
    (∃ x, x ∉ V_t t.castSucc ∧ V_t t.succ = insert x (V_t t.castSucc)) ∨
    (∃ x, x ∈ V_t t.castSucc ∧ V_t t.succ = (V_t t.castSucc).erase x)
