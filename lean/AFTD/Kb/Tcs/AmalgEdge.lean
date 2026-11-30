import AFTD.Prelude
import AFTD.Kb.Tcs.AmalgamColor
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# amalg_edge

Topic: combinatorics   Node: 7ec9e1ebae71

Provenance: formalization of a published result. Source: arXiv:2611.30718 Definition 2.1

The function amalg_edge c d p q assigns to grid points p and q in X × Y the value AmalgamColor.loop if p = q, AmalgamColor.vertical s(p.2, q.2) if p.1 = q.1, AmalgamColor.horizontal (c s(p.1, q.1)) if p.2 = q.2, and AmalgamColor.diagonal (c s(p.1, q.1)) (d s(p.2, q.2)) (decide (p.1 < q.1 ↔ p.2 < q.2)) otherwise.
-/

open Classical in
/-- The color of an ordered pair of vertices under amalgamation. -/
def amalg_edge {X Y α β : Type*} [LinearOrder X] [LinearOrder Y]
    (c : Sym2 X → α) (d : Sym2 Y → β) (p q : X × Y) : AmalgamColor Y α β := if p.1 = q.1 then
    if p.2 = q.2 then AmalgamColor.loop
    else AmalgamColor.vertical s(p.2, q.2)
  else if p.2 = q.2 then AmalgamColor.horizontal (c s(p.1, q.1))
  else AmalgamColor.diagonal (c s(p.1, q.1)) (d s(p.2, q.2)) (decide (p.1 < q.1 ↔ p.2 < q.2))
