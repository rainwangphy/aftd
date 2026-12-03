import AFTD.Prelude

/-!
# graph_glue_right_vertex

Topic: graphs   Node: 2cca101cb39f

Provenance: helper lemma. Connectivity structure of a one-root graph gluing, for arXiv:2612.00029, Conjecture 1.

Map a vertex of the right graph into the glued graph, identifying its root with the left root.
-/

def graph_glue_right_vertex {V W : Type*} [DecidableEq W]
    (x : V) (r w : W) : V ⊕ {z : W // z ≠ r} :=
  if h : w = r then Sum.inl x else Sum.inr ⟨w,h⟩
