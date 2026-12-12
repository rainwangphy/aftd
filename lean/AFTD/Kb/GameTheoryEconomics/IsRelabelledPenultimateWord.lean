import AFTD.Prelude

/-!
# is_relabelled_penultimate_word

Topic: fair_division   Node: bcbea6ce59de

Provenance: formalization of a published result. Source: arXiv:2611.41596, Proposition 4.2 & Conjecture 4.4

Given a natural number n, a hypothesis hn : 2 ≤ n, and a picking sequence represented as a function W : Fin (2 * n - 1) → Fin n, is_relabelled_penultimate_word n hn W asserts that there exists a permutation π : Equiv.Perm (Fin n) such that W ⟨0, by omega⟩ = π ⟨n - 1, by omega⟩, for all k < n - 1, W ⟨1 + k, by omega⟩ = π ⟨k, by omega⟩, and for all k < n - 1, W ⟨n + k, by omega⟩ = π ⟨n - 2 - k, by omega⟩.
-/

/-- Relabelled order n 1 2 ... (n-1) (n-1) ... 2 1 of length 2n - 1 for n agents. -/
def is_relabelled_penultimate_word (n : ℕ) (hn : 2 ≤ n)
    (W : Fin (2 * n - 1) → Fin n) : Prop :=
  ∃ π : Equiv.Perm (Fin n),
    (W ⟨0, by omega⟩ = π ⟨n - 1, by omega⟩) ∧
    (∀ (k : ℕ) (hk : k < n - 1),
      W ⟨1 + k, by omega⟩ = π ⟨k, by omega⟩) ∧
    (∀ (k : ℕ) (hk : k < n - 1),
      W ⟨n + k, by omega⟩ = π ⟨n - 2 - k, by omega⟩)
