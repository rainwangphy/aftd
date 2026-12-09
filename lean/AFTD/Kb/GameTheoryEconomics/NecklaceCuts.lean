import AFTD.Prelude

/-!
# necklace_cuts

Topic: fair_division   Node: 73b5a25afe74

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.3

The number of cuts of a bisection is the number of transitions between the two parts along the open necklace.
-/

/-- The number of cuts of a bisection p, which is the number of transitions between the two parts. -/
def necklace_cuts (p : List Bool) : ℕ :=
  (p.zip p.tail).countP (fun (x, y) => x ≠ y)
