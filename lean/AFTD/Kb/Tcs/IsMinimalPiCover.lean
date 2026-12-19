import AFTD.Prelude

/-!
# is_minimal_pi_cover

Topic: combinatorics   Node: 72393d107aab

Provenance: formalization of a published result. Source: arXiv:2612.27071 Section 1

A set C is a minimal (p, i)-cover of a hypergraph F if |C| = p + i, every edge e of F intersects C in at least p vertices, and no proper subset of C satisfies this intersection property.
-/

/-- A set C is a minimal (p, i)-cover of a hypergraph F if |C| = p + i, |C ∩ e| ≥ p for all e ∈ F, and for every proper subset C' ⊂ C there exists e ∈ F with |C' ∩ e| < p. -/
def is_minimal_pi_cover {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (p i : ℕ) (C : Finset α) : Prop := C.card = p + i ∧ (∀ e ∈ F, p ≤ (C ∩ e).card) ∧ ∀ C' ⊂ C, ∃ e ∈ F, (C' ∩ e).card < p
