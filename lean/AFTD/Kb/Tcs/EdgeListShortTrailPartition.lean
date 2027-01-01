import AFTD.Prelude

/-!
# edge_list_short_trail_partition

Topic: algorithms   Node: 15600cb42e98

Provenance: formalization of a published result. Source: arXiv:2612.42422, Sections 1, 2 and 6.1. Use normalized trails since a nonsimple closed four-edge trail splits into two digons. The edge-list representation tracks copies by multiplicity.

For es : List (ℕ × ℕ), edge_list_short_trail_partition es is the proposition that there exists a list blocks : List (List (Sym2 ℕ)) whose flattening is a List.Perm of es mapped by e ↦ s(e.1,e.2), and every list b in blocks has one of three forms. It equals [s(u,v), s(u,v)] for distinct natural numbers u,v, or [s(u,v), s(v,w), s(w,u)] with [u,v,w].Nodup, or [s(u,v), s(v,w), s(w,z), s(z,u)] with [u,v,w,z].Nodup, all vertices natural numbers. Here s denotes the unordered pair. The permutation counts each occurrence separately.
-/

/-- A normalized short-trail partition of an undirected edge list into digons, triangles and simple squares, preserving multiplicities. -/
def edge_list_short_trail_partition (es : List (ℕ × ℕ)) : Prop :=
  ∃ blocks : List (List (Sym2 ℕ)),
    blocks.flatten.Perm (es.map fun e => s(e.1, e.2)) ∧
    ∀ b ∈ blocks,
      (∃ u v : ℕ, u ≠ v ∧ b = [s(u,v), s(u,v)]) ∨
      (∃ u v w : ℕ, [u,v,w].Nodup ∧ b = [s(u,v), s(v,w), s(w,u)]) ∨
      (∃ u v w z : ℕ, [u,v,w,z].Nodup ∧ b = [s(u,v), s(v,w), s(w,z), s(z,u)])
