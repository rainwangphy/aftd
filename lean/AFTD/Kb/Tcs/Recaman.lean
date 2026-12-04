import AFTD.Prelude

/-!
# recaman

Topic: combinatorics   Node: 95a7fc575b4f

Provenance: formalization of a published result. Source: arXiv:2612.03291 §1.1

The integer sequence a(n) defined by a(0) = 0, and a(n) = a(n-1) - n if a(n-1) >= n and a(n-1) - n has not yet appeared in a(0), ..., a(n-1), and a(n-1) + n otherwise.
-/

/-- Recamán's sequence a(n), starting at 0 and subtracting n when non-negative and unvisited, else adding n. -/
def recaman (n : ℕ) : ℕ :=
  let rec prefix_aux (k : ℕ) : List ℕ :=
    match k with
    | 0 => [0]
    | m + 1 =>
      let l := prefix_aux m
      let prev := l.headD 0
      let step := m + 1
      if step ≤ prev ∧ (prev - step) ∉ l then
        (prev - step) :: l
      else
        (prev + step) :: l
  (prefix_aux n).headD 0
