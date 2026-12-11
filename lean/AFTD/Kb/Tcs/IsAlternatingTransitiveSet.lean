import AFTD.Prelude

/-!
# is_alternating_transitive_set

Topic: combinatorics   Node: de7e205d395f

Provenance: formalization of a published result. Source: arXiv:2612.14000 Sec. 1.4, A parity identity for tournaments and the inducibility of carousels

A subset X of vertices of size m in a 2-coloured tournament (T, c) is alternating transitive if the induced tournament T[X] is transitive and the colours of its vertices alternate along the unique transitive order from source to sink.
-/

/-- A subset of size m is alternating transitive if it induces a transitive tournament whose vertices alternate in colour along the transitive order. -/
def is_alternating_transitive_set {V : Type*} [DecidableEq V] (T : Digraph V) (c : V → Bool) (m : ℕ) (X : Finset V) : Prop :=
  X.card = m ∧ ∃ f : Fin m → V, Function.Injective f ∧ Finset.image f Finset.univ = X ∧
    (∀ i j : Fin m, i < j → T.Adj (f i) (f j)) ∧
    (∀ (i : ℕ) (h : i + 1 < m), c (f ⟨i, by omega⟩) ≠ c (f ⟨i + 1, h⟩))
