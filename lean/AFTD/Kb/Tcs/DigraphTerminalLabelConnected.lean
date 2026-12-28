import AFTD.Prelude

/-!
# digraph_terminal_label_connected

Topic: graphs   Node: e5c81686c976

Provenance: formalization of a published result. Source: arXiv:2612.31750, Sec. 5

A digraph D is terminal-connecting for a set of terminals S if there exists an arc labeling such that every ordered pair of distinct vertices in S is connected by a temporal path.
-/

/-- D admits an arc labeling connecting all distinct pairs in S by temporal paths. -/
def digraph_terminal_label_connected {V : Type*} (D : Digraph V) (S : Set V) : Prop := ∃ lbl : V → V → ℕ, ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    ∃ (p : List V), p.Nodup ∧ p.head? = some u ∧ p.getLast? = some v ∧
      (∀ (i : ℕ) (hi : i + 1 < p.length), D.Adj (p.get ⟨i, Nat.lt_of_succ_lt hi⟩) (p.get ⟨i + 1, hi⟩)) ∧
      (∀ (i : ℕ) (hi : i + 2 < p.length),
        lbl (p.get ⟨i, Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_of_succ_lt hi)⟩) (p.get ⟨i + 1, Nat.lt_of_succ_lt hi⟩) <
        lbl (p.get ⟨i + 1, Nat.lt_of_succ_lt hi⟩) (p.get ⟨i + 2, hi⟩))
