import AFTD.Prelude

/-!
# has_index_one_oa

Topic: combinatorics   Node: cfe66f8c67ee

Provenance: formalization of a published result. Source: arXiv:2612.40199, Section 1, definition of an orthogonal array of index unity. Rows form a set since a fixed projection already distinguishes them. We use the standard parameter range t ≤ k.

An index-one orthogonal array of strength t, degree k and order v exists. We require v ≥ 2 and t ≤ k. There is a set A of rows Fin k → Fin v such that for every injective selection c of t columns and every ordered t-tuple y of symbols there is a unique row in A with entries y at c. This forces exactly v^t rows.
-/

def has_index_one_oa (t k v : ℕ) : Prop :=
  2 ≤ v ∧ t ≤ k ∧ ∃ A : Set (Fin k → Fin v),
    ∀ c : Fin t → Fin k, Function.Injective c →
    ∀ y : Fin t → Fin v, ∃! r, r ∈ A ∧ ∀ i, r (c i) = y i
