import AFTD.Prelude
import AFTD.Kb.Tcs.MultigraphFlipIndex
import AFTD.Kb.Tcs.Multigraph

/-!
# MultigraphFullCover

Topic: graphs   Node: 9a71cea98846

Provenance: formalization of a published result. Source: arXiv:2612.22875: Lower Bounds on the DP Color Function via Degeneracy

A full m-fold cover of a multigraph assigns a bijection between color sets along each edge, symmetric under reversing the edge endpoints.
-/

/-- A full m-fold cover of a multigraph. -/
structure MultigraphFullCover {V : Type*} (G : Multigraph V) (m : ℕ) where
  perm : ∀ (u v : V), Fin (G.mult u v) → Equiv.Perm (Fin m)
  inv : ∀ (u v : V) (k : Fin (G.mult u v)), perm v u (multigraph_flip_index G k) = (perm u v k).symm
