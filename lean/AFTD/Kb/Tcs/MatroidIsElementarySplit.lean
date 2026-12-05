import AFTD.Prelude

/-!
# matroid_is_elementary_split

Topic: combinatorics   Node: f954c772f5d8

Provenance: formalization of a published result. Source: arXiv:2612.05473 Section 2; Bérczi et al. (2023)

A matroid M of rank r is an elementary split matroid if M is finite and there exist a natural number m, hyperedges H : Fin m → Set α subsets of M.E, and integers rH : Fin m → ℕ such that: for all distinct i ≠ j, (H i ∩ H j).ncard ≤ rH i + rH j - r; for all i, (M.E \ H i).ncard + rH i ≥ r; and for all B ⊆ M.E, B is a base of M if and only if B.ncard = r and (B ∩ H i).ncard ≤ rH i for all i.
-/

/-- A finite matroid of rank r is elementary split if its bases are the r-element subsets satisfying upper bounds on intersections with hyperedges satisfying conditions (H1) and (H2). -/
def matroid_is_elementary_split {α : Type*} (M : Matroid α) (r : ℕ) : Prop := M.Finite ∧
  ∃ (m : ℕ) (H : Fin m → Set α) (rH : Fin m → ℕ),
    (∀ i, H i ⊆ M.E) ∧
    (∀ i j, i ≠ j → (H i ∩ H j).ncard ≤ rH i + rH j - r) ∧
    (∀ i, (M.E \ H i).ncard + rH i ≥ r) ∧
    (∀ B ⊆ M.E, M.IsBase B ↔ B.ncard = r ∧ ∀ i, (B ∩ H i).ncard ≤ rH i)
