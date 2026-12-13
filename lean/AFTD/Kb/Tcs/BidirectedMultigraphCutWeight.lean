import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut

/-!
# bidirected_multigraph_cut_weight

Topic: graphs   Node: 6c633628910d

Provenance: original. Related work: knowledgebase OP-3530

For a multigraph with edge ends src, tgt : E → V and edge weights f : E → ℤ, the circular mod-6 cut weight of a vertex subset S : Finset V is the sum over edges e in the cut δ(S) of min(f(e), 6 - f(e)).
-/

/-- The circular mod-6 cut weight of a vertex subset S in a multigraph with edge weighting f. -/
def bidirected_multigraph_cut_weight {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (f : E → ℤ) (S : Finset V) : ℤ :=
  ∑ e ∈ bidirected_multigraph_edge_cut src tgt S, min (f e) (6 - f e)
