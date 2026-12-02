import AFTD.Prelude
import AFTD.Kb.Tcs.UniquelyK4SaturatedMaxDegreeSixOrderTwelve

/-!
# op874_8vertex_signature_obstruction_graph_properties

Topic: graphs   Node: f34cb574e41a

Provenance: helper lemma. Finite signature-obstruction graph for OP-874.

The displayed 8-vertex graph is connected, cubic and bridgeless, and the displayed edges are a perfect matching.
-/

def op874_8vertex_signature_obstruction_graph_properties_edges : Finset (Sym2 (Fin 8)) :=
  {s(0,3),s(0,5),s(0,6),s(1,4),s(1,6),s(1,7),s(2,4),s(2,6),s(2,7),s(3,5),s(3,7),s(4,5)}

def op874_8vertex_signature_obstruction_graph_properties_M : Finset (Sym2 (Fin 8)) :=
  {s(0,3),s(1,6),s(2,7),s(4,5)}

def op874_8vertex_signature_obstruction_graph_properties_G : SimpleGraph (Fin 8) :=
  SimpleGraph.fromEdgeSet (↑op874_8vertex_signature_obstruction_graph_properties_edges : Set (Sym2 (Fin 8)))

instance op874_8vertex_signature_obstruction_graph_properties_decAdj :
    DecidableRel op874_8vertex_signature_obstruction_graph_properties_G.Adj := by
  intro u v
  dsimp [op874_8vertex_signature_obstruction_graph_properties_G, SimpleGraph.fromEdgeSet, Sym2.ToRel]
  infer_instance

instance op874_8vertex_signature_obstruction_graph_properties_decDeleteAdj (e : Sym2 (Fin 8)) :
    DecidableRel (op874_8vertex_signature_obstruction_graph_properties_G.deleteEdges {e}).Adj := by
  intro u v
  dsimp [SimpleGraph.deleteEdges]
  infer_instance

instance op874_8vertex_signature_obstruction_graph_properties_decBridge (e : Sym2 (Fin 8)) :
    Decidable (op874_8vertex_signature_obstruction_graph_properties_G.IsBridge e) :=
  Quotient.recOnSubsingleton (s := Sym2.Rel.setoid (Fin 8)) e fun ⟨u, v⟩ =>
    decidable_of_iff (¬(op874_8vertex_signature_obstruction_graph_properties_G.deleteEdges {s(u, v)}).Reachable u v)
      SimpleGraph.isBridge_iff.symm

theorem op874_8vertex_signature_obstruction_graph_properties :
  let edges : Finset (Sym2 (Fin 8)) := {s(0,3),s(0,5),s(0,6),s(1,4),s(1,6),s(1,7),s(2,4),s(2,6),s(2,7),s(3,5),s(3,7),s(4,5)}
  let M : Finset (Sym2 (Fin 8)) := {s(0,3),s(1,6),s(2,7),s(4,5)}
  let G : SimpleGraph (Fin 8) := SimpleGraph.fromEdgeSet (↑edges : Set (Sym2 (Fin 8)))
  G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e : Sym2 (Fin 8), ¬ G.IsBridge e) ∧
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ (∀ v : Fin 8, ∃! e : Sym2 (Fin 8), e ∈ M ∧ v ∈ e) := by
  change op874_8vertex_signature_obstruction_graph_properties_G.Connected ∧
    op874_8vertex_signature_obstruction_graph_properties_G.IsRegularOfDegree 3 ∧
    (∀ e : Sym2 (Fin 8), ¬ op874_8vertex_signature_obstruction_graph_properties_G.IsBridge e) ∧
    (∀ e ∈ op874_8vertex_signature_obstruction_graph_properties_M,
      e ∈ op874_8vertex_signature_obstruction_graph_properties_G.edgeSet) ∧
    (∀ v : Fin 8, ∃! e : Sym2 (Fin 8),
      e ∈ op874_8vertex_signature_obstruction_graph_properties_M ∧ v ∈ e)
  refine ⟨by decide, ?_, by decide, by decide, by decide⟩
  change ∀ v, op874_8vertex_signature_obstruction_graph_properties_G.degree v = 3
  decide
