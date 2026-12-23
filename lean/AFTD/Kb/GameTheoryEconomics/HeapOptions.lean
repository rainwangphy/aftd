import AFTD.Prelude

/-!
# heap_options

Topic: combinatorial_games   Node: ebf8f6279ddf

Provenance: formalization of a published result. Source: arXiv:2612.33204 Section 2.1

The set heap_options d0 d1 d2 h of replacement multisets of positive integers R : Multiset ℕ+ for a positive integer heap size h : ℕ+ under natural number octal digits d0, d1, d2 : ℕ, consisting of all R : Multiset ℕ+ satisfying at least one of: (1) d0 / 4 % 2 = 1 and R = {h1, h2} for some positive integers h1, h2 : ℕ+ with h1 + h2 = h; (2) d1 % 2 = 1, h = 1, and R = 0 (the empty multiset); (3) d1 / 2 % 2 = 1, h > 1, and R = {h'} for some h' : ℕ+ with h' + 1 = h; (4) d1 / 4 % 2 = 1, h ≥ 3, and R = {h1, h2} for some h1, h2 : ℕ+ with h1 + h2 + 1 = h; (5) d2 % 2 = 1, h = 2, and R = 0; (6) d2 / 2 % 2 = 1, h > 2, and R = {h'} for some h' : ℕ+ with h' + 2 = h; or (7) d2 / 4 % 2 = 1, h ≥ 4, and R = {h1, h2} for some h1, h2 : ℕ+ with h1 + h2 + 2 = h.
-/

/-- The set of replacement multisets when playing on a single heap of size h under digits d0, d1, d2. -/
def heap_options (d0 d1 d2 : ℕ) (h : ℕ+) : Set (Multiset ℕ+) :=
  { R | (d0 / 4 % 2 = 1 ∧ ∃ h1 h2 : ℕ+, (h1 : ℕ) + (h2 : ℕ) = (h : ℕ) ∧ R = {h1, h2}) ∨
        (d1 % 2 = 1 ∧ (h : ℕ) = 1 ∧ R = 0) ∨
        (d1 / 2 % 2 = 1 ∧ (h : ℕ) > 1 ∧ ∃ h' : ℕ+, (h' : ℕ) + 1 = (h : ℕ) ∧ R = {h'}) ∨
        (d1 / 4 % 2 = 1 ∧ (h : ℕ) ≥ 3 ∧ ∃ h1 h2 : ℕ+, (h1 : ℕ) + (h2 : ℕ) + 1 = (h : ℕ) ∧ R = {h1, h2}) ∨
        (d2 % 2 = 1 ∧ (h : ℕ) = 2 ∧ R = 0) ∨
        (d2 / 2 % 2 = 1 ∧ (h : ℕ) > 2 ∧ ∃ h' : ℕ+, (h' : ℕ) + 2 = (h : ℕ) ∧ R = {h'}) ∨
        (d2 / 4 % 2 = 1 ∧ (h : ℕ) ≥ 4 ∧ ∃ h1 h2 : ℕ+, (h1 : ℕ) + (h2 : ℕ) + 2 = (h : ℕ) ∧ R = {h1, h2}) }
