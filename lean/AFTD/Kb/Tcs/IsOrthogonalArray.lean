import AFTD.Prelude

/-!
# is_orthogonal_array

Topic: combinatorics   Node: 1ad46d63069a

Provenance: formalization of a published result. Source: scout/2612-40199-a-lower-bound-for-the-existence-of-oa-3-5-v.md:136-141

An orthogonal array of strength t, degree k, and index unity on alphabet α is a set of rows A ⊆ (Fin k → α) such that for any choice of t distinct columns and any ordered t-tuple of symbols, exactly one row in A agrees with that tuple on those columns.
-/

/-- An index-one orthogonal array of strength t on alphabet α with k columns. -/
def is_orthogonal_array (t : ℕ) {k : ℕ} {α : Type*} (A : Set (Fin k → α)) : Prop :=
  ∀ c : Fin t → Fin k, Function.Injective c →
    ∀ y : Fin t → α, ∃! r, r ∈ A ∧ ∀ i, r (c i) = y i
