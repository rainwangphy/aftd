import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.In1261SevenForbiddenOrdered
import AFTD.Kb.Tcs.IsKExtendable
import AFTD.Kb.Tcs.IsKFactorCritical
import AFTD.Kb.Tcs.In1261SevenAnticompletePairs
import AFTD.Kb.Tcs.In1261SevenMinimumDegree
import AFTD.Kb.Tcs.In1261SevenFullCrossThreeDefects
import AFTD.Kb.Tcs.In1261SevenTargetEdgeNotExtendible
import AFTD.Kb.Tcs.In1261SevenControlFactorcriticalBlocks
import AFTD.Kb.Tcs.In1261SevenControlSeparator

/-!
# in1277_seven_control_example_of_extendible

Topic: graphs   Node: aa7a68e78aec

Provenance: helper lemma. OP-1957: conditional assembly of the seven-block control certificates, experiment 43349; arXiv:2611.22690.

If the explicit seven-block control is 7-extendible, then there is a graph G on vertices 0 through 27. Let A={0,1,2,3,4,5,6}, B={7,8,9,10,11,12,13}, C={14,15,16,17,18,19,20}, and D={21,22,23,24,25,26,27}. There are no edges from A to B or from C to D. Every vertex has degree at least 16. For every partition of all vertices into pairwise disjoint sets X,U,V with U and V nonempty and no edges between U and V, X has at least 14 vertices. The four induced subgraphs on A,B,C,D are each 1-factor-critical. G is 7-extendible, but deleting edge 0–14 destroys 7-extendibility. Vertex 0 is adjacent to every vertex in C, and the vertices in A nonadjacent to 14 are exactly 1, 2 and 3.
-/

set_option maxHeartbeats 4000000
set_option linter.all false
local instance  aftdLocal_b2abf5b23bb44524_0 : DecidableRel in1261_seven_graph.Adj := by
  unfold in1261_seven_graph in1261_seven_forbidden_ordered
  infer_instance

theorem in1277_seven_control_example_of_extendible (hext : is_k_extendable in1261_seven_graph 7) :
    ∃ G : SimpleGraph (Fin 28),
      let A : Finset (Fin 28) := {0,1,2,3,4,5,6};
      let B : Finset (Fin 28) := {7,8,9,10,11,12,13};
      let C : Finset (Fin 28) := {14,15,16,17,18,19,20};
      let D : Finset (Fin 28) := {21,22,23,24,25,26,27};
      (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) ∧
      (∀ c ∈ C, ∀ d ∈ D, ¬ G.Adj c d) ∧
      (∀ v, ∃ N : Finset (Fin 28), 16 ≤ N.card ∧ ∀ w ∈ N, G.Adj v w) ∧
      (∀ X U V : Finset (Fin 28), U.Nonempty → V.Nonempty →
        Disjoint X U → Disjoint X V → Disjoint U V → X ∪ U ∪ V = Finset.univ →
        (∀ u ∈ U, ∀ v ∈ V, ¬ G.Adj u v) → 14 ≤ X.card) ∧
      is_k_factor_critical (G.induce {v | v ∈ A}) 1 ∧
      is_k_factor_critical (G.induce {v | v ∈ B}) 1 ∧
      is_k_factor_critical (G.induce {v | v ∈ C}) 1 ∧
      is_k_factor_critical (G.induce {v | v ∈ D}) 1 ∧
      is_k_extendable G 7 ∧
      ¬ is_k_extendable (G.deleteEdges {s((0 : Fin 28),(14 : Fin 28))}) 7 ∧
      (∀ c ∈ C, G.Adj 0 c) ∧
      (∀ a ∈ A, (¬ G.Adj a 14 ↔ a = 1 ∨ a = 2 ∨ a = 3)) := by
  have hdefects : ∀ a ∈ ({0,1,2,3,4,5,6} : Finset (Fin 28)),
      (¬ in1261_seven_graph.Adj a 14 ↔ a = 1 ∨ a = 2 ∨ a = 3) := by decide
  have hdeg : ∀ v, ∃ N : Finset (Fin 28), 16 ≤ N.card ∧ ∀ w ∈ N, in1261_seven_graph.Adj v w := by
    intro v
    exact ⟨in1261_seven_graph.neighborFinset v, in1261_seven_minimum_degree v, by
      intro w hw
      simpa only [SimpleGraph.mem_neighborFinset] using hw⟩
  refine ⟨in1261_seven_graph, ?_⟩
  dsimp only
  exact ⟨in1261_seven_anticomplete_pairs.1, in1261_seven_anticomplete_pairs.2,
    hdeg, in1261_seven_control_separator,
    in1261_seven_control_factorcritical_blocks.1,
    in1261_seven_control_factorcritical_blocks.2.1,
    in1261_seven_control_factorcritical_blocks.2.2.1,
    in1261_seven_control_factorcritical_blocks.2.2.2,
    hext, in1261_seven_target_edge_not_extendible,
    in1261_seven_full_cross_three_defects.1, hdefects⟩
