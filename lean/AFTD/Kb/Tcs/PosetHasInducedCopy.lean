import AFTD.Prelude

/-!
# poset_has_induced_copy

Topic: combinatorics   Node: ad9aa2fc52cf

Provenance: formalization of a published result. Source: arXiv:2612.44961 Sec. 1

A family F of subsets of {0, ..., n-1} contains an induced copy of a poset P if there exists an order embedding from P into the Boolean lattice of subsets of {0, ..., n-1} whose range is contained in F.
-/

/-- A family F of subsets of Fin n contains an induced copy of a poset P if there is an order embedding of P into Finset (Fin n) with image in F. -/
def poset_has_induced_copy (P : Type*) [PartialOrder P] {n : ℕ} (F : Finset (Finset (Fin n))) : Prop := ∃ f : P ↪o Finset (Fin n), ∀ p, f p ∈ F
