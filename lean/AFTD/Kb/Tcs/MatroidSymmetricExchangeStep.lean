import AFTD.Prelude

/-!
# matroid_symmetric_exchange_step

Topic: combinatorics   Node: f7b766c6f104

Provenance: formalization of a published result. Source: arXiv:2612.05473 Section 2

Two sequences of subsets X and X' indexed by Fin k in a matroid M are related by a symmetric exchange if there exist distinct indices i, j : Fin k, an element x ∈ X i \ X j, and an element y ∈ X j \ X i such that insert y (X i \ {x}) is a base of M, insert x (X j \ {y}) is a base of M, X' i is insert y (X i \ {x}), X' j is insert x (X j \ {y}), and X' l = X l for all l ≠ i, j.
-/

/-- A symmetric exchange step swaps an element x in X i \\ X j with an element y in X j \\ X i preserving bases. -/
def matroid_symmetric_exchange_step {α : Type*} (M : Matroid α) {k : ℕ} (X X' : Fin k → Set α) : Prop := ∃ (i j : Fin k) (x y : α), i ≠ j ∧
    x ∈ X i \ X j ∧ y ∈ X j \ X i ∧
    M.IsBase (insert y (X i \ {x})) ∧
    M.IsBase (insert x (X j \ {y})) ∧
    X' i = insert y (X i \ {x}) ∧
    X' j = insert x (X j \ {y}) ∧
    ∀ l, l ≠ i → l ≠ j → X' l = X l
