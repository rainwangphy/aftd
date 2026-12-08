import AFTD.Prelude

/-!
# thetaOneNineNineGraph

Topic: graphs   Node: ddf06f2e3bb9

Provenance: formalization of a published result. Source: arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs), Sec. 7: the union of two decagons meeting in exactly one edge is Θ(1,9,9), with 18 vertices and 19 edges

thetaOneNineNineGraph is the simple graph on Fin 18 defined as SimpleGraph.fromRel of the relation r i j := j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 17) ∨ (i.val = 0 ∧ j.val = 9) on i j : Fin 18. It is the 18-cycle 0, 1, ..., 17, 0 together with the chord {0, 9}, i.e. the theta graph Θ(1,9,9): the vertices 0 and 9 are joined by three internally disjoint paths of lengths 1, 9 and 9 (18 vertices, 19 edges).
-/

def thetaOneNineNineGraph : SimpleGraph (Fin 18) :=
  SimpleGraph.fromRel fun i j : Fin 18 => j.val = i.val + 1 ∨ (i.val = 0 ∧ j.val = 17) ∨ (i.val = 0 ∧ j.val = 9)
