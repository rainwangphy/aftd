import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraph

/-!
# bidirected_relabel

Topic: graphs   Node: d479b8c4958a

Provenance: helper lemma. step towards signed_cubic_zero_mean_congruent_six_flows_of_card_lt_eight

Relabel the vertices and edges of a bidirected multigraph along equivalences ev and ef.
-/

/-- Transport a bidirected multigraph along a vertex equivalence and an edge equivalence. -/
def bidirected_relabel {V E V' E' : Type*} (G : BidirectedMultigraph V E)
    (ev : V ≃ V') (ef : E ≃ E') : BidirectedMultigraph V' E' where
  src := fun e => ev (G.src (ef.symm e))
  tgt := fun e => ev (G.tgt (ef.symm e))
  srcDir := fun e => G.srcDir (ef.symm e)
  tgtDir := fun e => G.tgtDir (ef.symm e)
  srcDir_mem := fun e => G.srcDir_mem (ef.symm e)
  tgtDir_mem := fun e => G.tgtDir_mem (ef.symm e)
