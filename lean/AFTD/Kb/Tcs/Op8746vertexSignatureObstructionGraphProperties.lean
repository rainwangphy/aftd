import AFTD.Prelude
import AFTD.Kb.Tcs.UniquelyK4SaturatedMaxDegreeSixOrderTwelve

/-!
# op874_6vertex_signature_obstruction_graph_properties

Topic: graphs   Node: 88761425bf50

Provenance: helper lemma. Finite signature-obstruction graph for OP-874.

The displayed 6-vertex graph is connected, cubic and bridgeless, and the displayed edges are a perfect matching.
-/

theorem op874_6vertex_signature_obstruction_graph_properties :
  let edges : Finset (Sym2 (Fin 6)) := {s(0,2),s(0,3),s(0,4),s(1,3),s(1,4),s(1,5),s(2,4),s(2,5),s(3,5)}
  let M : Finset (Sym2 (Fin 6)) := {s(0,2),s(1,4),s(3,5)}
  let G : SimpleGraph (Fin 6) := SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin 6)))
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e : Sym2 (Fin 6), ¬ G.IsBridge e) ∧
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ (∀ v : Fin 6, ∃! e : Sym2 (Fin 6), e ∈ M ∧ v ∈ e) := by
  intro edges M G
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · show ∀ v : Fin 6, G.degree v = 3
    decide +kernel
  · have hdel : ∀ x y : Fin 6, (G.deleteEdges {s(x,y)}).Reachable x y := by decide +kernel
    intro e
    refine Sym2.ind (fun x y => ?_) e
    rw [SimpleGraph.isBridge_iff]
    exact fun h => h (hdel x y)
  · decide +kernel
  · decide +kernel
