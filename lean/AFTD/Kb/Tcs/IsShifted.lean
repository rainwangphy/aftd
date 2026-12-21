import AFTD.Prelude

/-!
# is_shifted

Topic: combinatorics   Node: d762b1f39935

Provenance: formalization of a published result. Source: arXiv:2612.24373 Section 1 (lines 273-275)

A family F of subsets of Fin n is shifted if whenever F' is in F, and i < j in Fin n with j in F' and i not in F', the set obtained by replacing j with i (insert i (F'.erase j)) also belongs to F.
-/

/-- A family of subsets of Fin n is shifted if it is closed under replacing an element with a smaller element. -/
def is_shifted {n : ℕ} (ℱ : Finset (Finset (Fin n))) : Prop := ∀ F ∈ ℱ, ∀ (i j : Fin n), i < j → j ∈ F → i ∉ F → insert i (F.erase j) ∈ ℱ
