import AFTD.Prelude

/-!
# necklace_is_flip

Topic: fair_division   Node: c9a68bc484e3

Provenance: formalization of a published result. Source: arXiv:2612.09956, Section 4.7

Given a two-color necklace word w : List Bool and two bisection indicator lists p, p' : List Bool of the same length as w, necklace_is_flip w p p' asserts that there exist two indices i < j in Fin w.length such that w has the same color at i and j, p has opposite indicator values at i and j, p' swaps the indicator values of p at i and j, and p' agrees with p at every other index k.
-/

/-- A flip exchanges two beads of the same color on opposite sides of a bisection. -/
def necklace_is_flip (w p p' : List Bool) : Prop :=
  p.length = w.length ∧ p'.length = w.length ∧
  ∃ i : Fin w.length, ∃ j : Fin w.length, i < j ∧
    w[i.val]? = w[j.val]? ∧
    p[i.val]? ≠ p[j.val]? ∧
    p'[i.val]? = p[j.val]? ∧
    p'[j.val]? = p[i.val]? ∧
    ∀ k : Fin w.length, k ≠ i → k ≠ j → p'[k.val]? = p[k.val]?
