import AFTD.Prelude

/-!
# is_left_shifted

Topic: combinatorics   Node: a798cc9f77eb

Provenance: formalization of a published result. Source: arXiv:2612.17085 Definition 2.1

A hypergraph family F of subsets of Fin n is left-shifted if whenever e is in F, j is in e, i is not in e, and i < j, the set obtained by replacing j with i in e is also in F.
-/

/-- A hypergraph family on Fin n is left-shifted if replacing an element of an edge by a smaller element yields another edge. -/
def is_left_shifted {n : ℕ} (F : Finset (Finset (Fin n))) : Prop := ∀ e ∈ F, ∀ (i j : Fin n), j ∈ e → i ∉ e → i < j → insert i (e.erase j) ∈ F
