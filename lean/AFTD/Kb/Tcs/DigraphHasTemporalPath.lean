import AFTD.Prelude

/-!
# digraph_has_temporal_path

Topic: graphs   Node: ed597ebdb363

Provenance: formalization of a published result. Source: arXiv:2612.31750, Sec. 2

In a digraph D with arc labeling lbl : V → V → ℕ, a temporal path from u to v is a simple directed path from u to v along which the arc labels are strictly increasing.
-/

/-- A simple directed path in D from u to v with strictly increasing time labels. -/
def digraph_has_temporal_path {V : Type*} (D : Digraph V) (lbl : V → V → ℕ) (u v : V) : Prop := ∃ (p : List V), p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
    (∀ (i : ℕ) (hi : i + 1 < p.length), D.Adj (p.get ⟨i, Nat.lt_of_succ_lt hi⟩) (p.get ⟨i + 1, hi⟩)) ∧
    (∀ (i : ℕ) (hi : i + 2 < p.length),
      lbl (p.get ⟨i, Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_of_succ_lt hi)⟩) (p.get ⟨i + 1, Nat.lt_of_succ_lt hi⟩) <
      lbl (p.get ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (p.get ⟨i + 2, hi⟩))
