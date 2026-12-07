import AFTD.Prelude

/-!
# degree_seven_extension

Topic: graphs   Node: 6930b0597102

Provenance: formalization of a published result. Source: arXiv:2612.04223, Appendix A

The nine-vertex graph formed by a graph R on 7 vertices along with two vertices v (inr 0) complete to R and c (inr 1) adjacent to a given neighborhood in R, with an optional edge between v and c.
-/

/-- The nine-vertex extension of a graph R on Fin 7 with vertices v (inr 0) and c (inr 1). -/
def degree_seven_extension (R : SimpleGraph (Fin 7)) (c_nbrs : Finset (Fin 7)) (has_vc : Bool := false) :
    SimpleGraph (Fin 7 ⊕ Fin 2) := SimpleGraph.fromRel fun x y =>
    match x, y with
    | .inl a, .inl b => R.Adj a b
    | .inr 0, .inl _ => True
    | .inr 1, .inl a => a ∈ c_nbrs
    | .inr 0, .inr 1 => (has_vc = true)
    | _, _ => False
