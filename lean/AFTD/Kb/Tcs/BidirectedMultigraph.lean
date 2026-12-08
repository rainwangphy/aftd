import AFTD.Prelude

/-!
# BidirectedMultigraph

Topic: graphs   Node: 6a97ea15496a

Provenance: formalization of a published result. Source: arXiv:2612.06685

A bidirected multigraph on vertex type V and edge type E assigns to each edge e a source and target vertex, together with end directions srcDir(e), tgtDir(e) in {-1, 1}.
-/

/-- A bidirected multigraph with vertex type V and edge type E, specifying endpoints and end directions in {-1, 1}. -/
structure BidirectedMultigraph (V : Type*) (E : Type*) where
  src : E → V
  tgt : E → V
  srcDir : E → Int
  tgtDir : E → Int
  srcDir_mem : ∀ e, srcDir e = 1 ∨ srcDir e = -1
  tgtDir_mem : ∀ e, tgtDir e = 1 ∨ tgtDir e = -1
