import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut

/-!
# bidirected_multigraph_edge_cut_univ

Topic: graphs   Node: dd4e4bbe14a6

Provenance: helper lemma. Sanity lemma for bidirected_multigraph_edge_cut (OP-3190).

The edge cut of the whole vertex set is empty.
-/

theorem bidirected_multigraph_edge_cut_univ {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) :
    bidirected_multigraph_edge_cut src tgt Finset.univ = ∅ := by
  simp [bidirected_multigraph_edge_cut]
