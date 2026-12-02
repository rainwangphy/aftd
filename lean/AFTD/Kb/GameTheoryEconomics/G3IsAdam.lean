import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.G3Vertex

/-!
# g3_is_adam

Topic: combinatorial_games   Node: b87234f9cbb9

Provenance: formalization of a published result. Source: arXiv:2611.38855 Example 3.1

A vertex of G3 belongs to Adam if and only if it is c1 or c2; all other vertices belong to Eve.
-/

/-- Predicate identifying Adam's choice vertices c1 and c2 in G3. -/
def g3_is_adam (v : G3Vertex) : Bool := match v with
  | G3Vertex.c1 | G3Vertex.c2 => true
  | _ => false
