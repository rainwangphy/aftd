import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowSub
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlowMulLeft
import AFTD.Kb.Tcs.BidirectedMultigraphCongruentSixFlowLiftOfBinarySolution
import AFTD.Kb.Tcs.FiveEdgeConnectedBalancedModSixFlowHasBinarySolution

/-!
# five_edge_connected_balanced_mod_six_flow_congruent_six_flow_lift

Topic: graphs   Node: 6f81333b1516

Provenance: original. Related work: OP-3190, first question. arXiv:2612.06685 (Every flow-admissible signed graph has a nowhere-zero 8-flow), Appendix A, proves congruent lifting with values up to 7 for 3-edge-connected signed graphs by a degree-constrained factor theorem; the bound 5 fails at edge-connectivity 3 and 4 (four_edge_connected_balanced_mod_six_flow_without_congruent_six_flow_lift).

A bidirected (signed) multigraph with loops and parallel edges allowed is given by a vertex type V, an edge type E, maps src tgt : E → V naming the two ends of each edge (a loop has src e = tgt e) and Boolean maps srcOut tgtOut : E → Bool, true when that end is directed away from its vertex; an edge e is negative exactly when srcOut e = tgtOut e and positive otherwise. Let V and E be finite. Suppose the multigraph is 5-edge-connected: every nonempty S : Finset V with S ≠ Finset.univ has (bidirected_multigraph_edge_cut src tgt S).card ≥ 5. Let f : E → ℤ with 1 ≤ f e ≤ 5 for every edge e be a Z/6Z-flow (6 divides bidirected_multigraph_net_flow src tgt srcOut tgtOut f v for every vertex v) that is balanced (the number of negative edges e, srcOut e = tgtOut e, with f e odd is even). Then there is an integer flow φ : E → ℤ (bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0 for every v) with 1 ≤ |φ e| ≤ 5 and 6 ∣ φ e − f e for every edge e.
-/

theorem five_edge_connected_balanced_mod_six_flow_congruent_six_flow_lift {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      5 ≤ (bidirected_multigraph_edge_cut src tgt S).card)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card) :
    ∃ φ : E → ℤ,
      (∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut φ v = 0) ∧
      ∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ 5 ∧ (6 : ℤ) ∣ φ e - f e := by
  obtain ⟨x, hx, hdiv⟩ := five_edge_connected_balanced_mod_six_flow_has_binary_solution
    src tgt srcOut tgtOut f hconn hf hflow hbal
  exact bidirected_multigraph_congruent_six_flow_lift_of_binary_solution
    src tgt srcOut tgtOut f hf x hx hdiv
