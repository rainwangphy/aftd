import AFTD.Prelude

/-!
# is_cyclic_skew_room_square

Topic: combinatorics   Node: 4fb0fddb9748

Provenance: formalization of a published result. Source: arXiv:2612.48446 Section 3.1

The predicate is_cyclic_skew_room_square takes a natural number v : ℕ and an array M : ZMod v → ZMod v → Option (Sym2 (Option (ZMod v))), and asserts that all of the following seven conditions hold: (1) for all i, j : ZMod v and p : Sym2 (Option (ZMod v)), if M i j = some p, then ¬ p.IsDiag; (2) for every row i : ZMod v and every symbol x : Option (ZMod v), there exists a unique column j : ZMod v such that ∃ p, M i j = some p ∧ x ∈ p; (3) for every column j : ZMod v and every symbol x : Option (ZMod v), there exists a unique row i : ZMod v such that ∃ p, M i j = some p ∧ x ∈ p; (4) for every unordered pair p : Sym2 (Option (ZMod v)) that is not diagonal (¬ p.IsDiag), there exists a unique cell : ZMod v × ZMod v such that M cell.1 cell.2 = some p; (5) for every g : ZMod v, M g g = some s(none, some g); (6) for all i, j : ZMod v with i ≠ j, (M i j).isSome ∧ (M j i).isNone ∨ (M i j).isNone ∧ (M j i).isSome; and (7) for all i, j : ZMod v, M (i + 1) (j + 1) = (M i j).map (Sym2.map (Option.map (· + 1))).
-/

/-- Predicate for an array indexed by ZMod v to be a cyclic skew Room square of side v. -/
def is_cyclic_skew_room_square (v : ℕ)
    (M : ZMod v → ZMod v → Option (Sym2 (Option (ZMod v)))) : Prop :=
  (∀ i j p, M i j = some p → ¬ p.IsDiag) ∧
  (∀ (i : ZMod v) (x : Option (ZMod v)), ∃! j : ZMod v, ∃ p, M i j = some p ∧ x ∈ p) ∧
  (∀ (j : ZMod v) (x : Option (ZMod v)), ∃! i : ZMod v, ∃ p, M i j = some p ∧ x ∈ p) ∧
  (∀ p : Sym2 (Option (ZMod v)), ¬ p.IsDiag → ∃! cell : ZMod v × ZMod v, M cell.1 cell.2 = some p) ∧
  (∀ g : ZMod v, M g g = some s(none, some g)) ∧
  (∀ i j : ZMod v, i ≠ j → ((M i j).isSome ∧ (M j i).isNone ∨ (M i j).isNone ∧ (M j i).isSome)) ∧
  (∀ i j : ZMod v, M (i + 1) (j + 1) = (M i j).map (Sym2.map (Option.map (· + 1))))
