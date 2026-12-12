import AFTD.Prelude

/-!
# is_snake_word

Topic: fair_division   Node: c54345aedde7

Provenance: formalization of a published result. Source: arXiv:2611.41596, Proposition 4.3

Given a natural number n and a picking sequence represented as a function W : Fin (2 * n) → Fin n, is_snake_word n W asserts that there exist permutations π, σ : Equiv.Perm (Fin n) such that for all t : Fin n, W ⟨t.val, by omega⟩ = σ t, for all k : Fin n, W ⟨n + k.val, by omega⟩ = π ⟨n - 1 - k.val, by omega⟩, and for all a : Fin n, (σ.symm (π a)).val ≤ a.val + 1.
-/

/-- Snake-like drafting sequence of length 2n for n agents. -/
def is_snake_word (n : ℕ) (W : Fin (2 * n) → Fin n) : Prop :=
  ∃ (π σ : Equiv.Perm (Fin n)),
    (∀ t : Fin n, W ⟨t.val, by omega⟩ = σ t) ∧
    (∀ k : Fin n, W ⟨n + k.val, by omega⟩ = π ⟨n - 1 - k.val, by omega⟩) ∧
    (∀ a : Fin n, (σ.symm (π a)).val ≤ a.val + 1)
