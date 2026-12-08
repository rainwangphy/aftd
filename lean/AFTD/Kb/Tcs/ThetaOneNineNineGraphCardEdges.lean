import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaOneNineNineGraph

/-!
# theta_one_nine_nine_graph_card_edges

Topic: graphs   Node: 8b3b83fe2905

Provenance: helper lemma. sanity lemma for the thrackle definitions used to state OP-3126 (arXiv:2612.06932 (Decagon pairs and an improved upper bound for thrackleable graphs))

The graph thetaOneNineNineGraph (the theta graph Θ(1,9,9) on Fin 18) has exactly 19 edges: thetaOneNineNineGraph.edgeSet.ncard = 19.
-/

instance thetaOneNineNineGraphDecidableAdj : DecidableRel thetaOneNineNineGraph.Adj := by
  unfold thetaOneNineNineGraph; infer_instance

theorem theta_one_nine_nine_graph_card_edges : thetaOneNineNineGraph.edgeSet.ncard = 19 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  decide +kernel
