import AFTD.Prelude

/-!
# sample_differs_at_most_one

Topic: learning   Node: d89862470147

Provenance: formalization of a published result. Source: arXiv:1402.2224

Two samples S, S' : Fin n → α differ in at most one entry, defined as: either S = S' or there exists an index i₀ : Fin n such that S i = S' i for all i ≠ i₀.
-/

/-- Two samples S, S' : Fin n → α differ in at most one entry (either S = S' or differing at a single index). -/
def sample_differs_at_most_one {α : Type*} {n : ℕ} (S S' : Fin n → α) : Prop := S = S' ∨ ∃ i₀ : Fin n, ∀ i : Fin n, i ≠ i₀ → S i = S' i
