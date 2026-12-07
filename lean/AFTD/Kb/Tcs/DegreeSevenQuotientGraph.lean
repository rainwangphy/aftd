import AFTD.Prelude
import AFTD.Kb.Tcs.DegreeSevenQuotientVertex

/-!
# degree_seven_quotient_graph

Topic: graphs   Node: 9e03113a9264

Provenance: formalization of a published result. Source: arXiv:2612.04223 Lemma A.1

Given a simple graph R on Fin 7 and a subset c_neighbors of Fin 7, degree_seven_quotient_graph R c_neighbors is the simple graph on DegreeSevenQuotientVertex in which R is induced on {r i}, v is adjacent to every vertex r i, c is adjacent to r i for each i in c_neighbors, and v and c are not adjacent.
-/

/-- The nine-vertex graph obtained by adding complete vertex v and high-degree vertex c to R. -/
def degree_seven_quotient_graph (R : SimpleGraph (Fin 7)) (c_neighbors : Finset (Fin 7)) : SimpleGraph DegreeSevenQuotientVertex := SimpleGraph.fromRel fun x y =>
  match x, y with
  | .r i, .r j => R.Adj i j
  | .v, .r _ => True
  | .c, .r i => i ∈ c_neighbors
  | _, _ => False
