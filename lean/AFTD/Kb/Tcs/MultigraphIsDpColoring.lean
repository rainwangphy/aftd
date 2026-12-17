import AFTD.Prelude
import AFTD.Kb.Tcs.MultigraphFullCover
import AFTD.Kb.Tcs.Multigraph

/-!
# multigraph_is_dp_coloring

Topic: graphs   Node: b8c39905e03b

Provenance: formalization of a published result. Source: arXiv:2612.22875: Lower Bounds on the DP Color Function via Degeneracy

A DP-coloring of a multigraph under a full cover is a vertex coloring that avoids the matched color pairs along every edge.
-/

/-- Predicate for an H-coloring of a multigraph under a full cover H. -/
def multigraph_is_dp_coloring {V : Type*} (G : Multigraph V) {m : ℕ} (cov : MultigraphFullCover G m) (c : V → Fin m) : Prop := ∀ (u v : V) (k : Fin (G.mult u v)), c v ≠ cov.perm u v k (c u)
