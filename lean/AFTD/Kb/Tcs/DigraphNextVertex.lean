import AFTD.Prelude

/-!
# digraph_next_vertex

Topic: graphs   Node: d8ec11790433

Provenance: formalization of a published result. Source: arXiv:2612.47691

The next vertex following a given vertex u along a path P.
-/

/-- The next vertex after u along a path P, or none if u does not appear or is the last vertex. -/
def digraph_next_vertex {α : Type*} [DecidableEq α] (P : List α) (u : α) : Option α :=
  match P with
  | [] => none
  | [_] => none
  | x :: y :: rest => if x = u then some y else digraph_next_vertex (y :: rest) u
