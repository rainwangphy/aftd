import AFTD.Prelude

/-!
# max_ll_dup_occurrence_intervals

Topic: combinatorics   Node: 523b3df62c9b

Provenance: formalization of a published result. Source: arXiv:2611.35916 Section 2.2

Given a type α with decidable equality and a list S : List α, max_ll_dup_occurrence_intervals S is the finite set (Finset) of triples (l, r, a) : ℕ × ℕ × α in (Finset.range S.length) ×ˢ (Finset.range S.length) ×ˢ S.toFinset satisfying l < r, S[l]? = some a, S[r]? = some a, and for all k ∈ Finset.Ioo l r, S[k]? ≠ some a.
-/

/-- The family of occurrence intervals between consecutive identical symbols in a string. -/
def max_ll_dup_occurrence_intervals {α : Type*} [DecidableEq α] (S : List α) : Finset (ℕ × ℕ × α) := ((Finset.range S.length ×ˢ Finset.range S.length ×ˢ S.toFinset).filter fun ⟨l, r, a⟩ =>
    l < r ∧
    S[l]? = some a ∧
    S[r]? = some a ∧
    ∀ k ∈ Finset.Ioo l r, S[k]? ≠ some a)
