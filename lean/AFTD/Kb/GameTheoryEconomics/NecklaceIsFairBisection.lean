import AFTD.Prelude

/-!
# necklace_is_fair_bisection

Topic: fair_division   Node: 7809c50e6bff

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.3

Given a two-color necklace word w : List Bool and a bisection indicator list p : List Bool, necklace_is_fair_bisection w p asserts that p has the same length as w, exactly half of the false beads in w have indicator true in p (twice the count of (false, true) in w.zip p equals w.count false), and exactly half of the true beads in w have indicator true in p (twice the count of (true, true) in w.zip p equals w.count true).
-/

/-- A bisection p of an open two-color necklace word w is fair if both colors are equally divided between the two parts. -/
def necklace_is_fair_bisection (w p : List Bool) : Prop :=
  p.length = w.length ∧
  (w.zip p).count (false, true) * 2 = w.count false ∧
  (w.zip p).count (true, true) * 2 = w.count true
