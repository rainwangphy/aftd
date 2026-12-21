import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphContractEdge

/-!
# simple_graph_contract_edge_adj

Topic: graphs   Node: e5aadd13cf1c

Provenance: helper lemma. Step in the proof of arXiv:2612.25268, Proposition 3 (PR-2927).

In the contraction of v into u, remaining vertices x,y are adjacent precisely when they are distinct and either x,y were adjacent or x=u and v,y were adjacent or y=u and v,x were adjacent.
-/

theorem simple_graph_contract_edge_adj {V : Type*} (G : SimpleGraph V) (u v : V)
    (x y : {w : V // w ≠ v}) :
    (simple_graph_contract_edge G u v).Adj x y ↔
      x ≠ y ∧ (G.Adj x.val y.val ∨ (x.val = u ∧ G.Adj v y.val) ∨
        (y.val = u ∧ G.Adj v x.val)) := by
  simp only [simple_graph_contract_edge,SimpleGraph.fromRel]
  grind [SimpleGraph.adj_comm]
