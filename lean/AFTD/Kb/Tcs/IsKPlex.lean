import AFTD.Prelude

/-!
# is_k_plex

Topic: combinatorics   Node: 30aa66b80d4a

Provenance: formalization of a published result. Source: arXiv:2612.50637 Section 1

Given a finite type α with decidable equality, a natural number k, a function L : α → α → α (where rows, columns, and symbols are all elements of the type α), and a finite set of cells P : Finset (α × α), P is a k-plex of L if every row r : α contains exactly k cells in P (cells with first coordinate r), every column c : α contains exactly k cells in P (cells with second coordinate c), and every symbol s : α appears exactly k times in P (cells p in P with L p.1 p.2 = s).
-/

/-- A k-plex in an array L : α → α → α is a subset of cells P containing exactly k entries in each row, column, and symbol. -/
def is_k_plex {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (L : α → α → α) (P : Finset (α × α)) : Prop :=
  (∀ r : α, (P.filter (fun p => p.1 = r)).card = k) ∧
  (∀ c : α, (P.filter (fun p => p.2 = c)).card = k) ∧
  (∀ s : α, (P.filter (fun p => L p.1 p.2 = s)).card = k)
