import AFTD.Prelude

/-!
# BidirectedSignedMultigraph

Topic: graphs   Node: f34894bd46f6

Provenance: formalization of a published result. Source: arXiv:2612.06685, Section 2

A signed multigraph with a fixed bidirection consists of vertex and edge sets with endpoint maps end1 and end2, an edge signature isNeg, and direction signs dir1, dir2 in {-1, 1} at each end such that their product is 1 on negative edges and -1 on positive edges.
-/

/-- A finite signed multigraph with a fixed bidirection on vertex type V and edge type E. -/
structure BidirectedSignedMultigraph (V : Type*) (E : Type*) where
  end1 : E → V
  end2 : E → V
  isNeg : E → Bool
  dir1 : E → ℤ
  dir2 : E → ℤ
  dir1_mem : ∀ e, dir1 e = 1 ∨ dir1 e = -1
  dir2_mem : ∀ e, dir2 e = 1 ∨ dir2 e = -1
  sign_compat : ∀ e, dir1 e * dir2 e = if isNeg e then 1 else -1
