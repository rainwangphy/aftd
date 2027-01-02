import AFTD.Prelude

/-!
# boolAlternations

Topic: circuits   Node: e7097ed103d3

Provenance: formalization of a published result. Source: scout/2612-50671-a-superpolynomial-lower-bound-for-read-r-branching-programs.md:735

The number of alternations in a list of Boolean values, counting how many times adjacent elements differ.
-/

/-- Number of alternations between adjacent elements in a list of Booleans. -/
def boolAlternations : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | s₁ :: s₂ :: rest => (if s₁ ≠ s₂ then 1 else 0) + boolAlternations (s₂ :: rest)
