import AFTD.Prelude
import AFTD.Kb.Tcs.Op2378PetersenGraphBasic
import AFTD.Kb.Tcs.Op2378PetersenGraph
import AFTD.Kb.Tcs.Op2378PetersenEdges

/-!
# op_2378_petersen_resistance_upper

Topic: graphs   Node: 77facbd529a1

Provenance: helper lemma. step towards op_2378_partial_r_two

There is a 2-element set of edges whose deletion leaves the witness graph 3-edge-colourable.
-/

set_option maxRecDepth 100000

def in1203u_E : Fin 15 → Sym2 (Fin 10) := ![s(0,1), s(0,4), s(0,5), s(1,2), s(1,6), s(2,3), s(2,7), s(3,4), s(3,8), s(4,9), s(5,7), s(5,8), s(6,8), s(6,9), s(7,9)]

def in1203u_C : Fin 15 → Fin 3 := ![0, 0, 1, 0, 2, 0, 1, 2, 0, 1, 0, 2, 1, 0, 2]

def in1203u_col (x : Sym2 (Fin 10)) : Fin 3 :=
  match (List.finRange 15).find? (fun i => in1203u_E i = x) with
  | some i => in1203u_C i
  | none => 0

theorem in1203u_col_E : ∀ i : Fin 15, in1203u_col (in1203u_E i) = in1203u_C i := by decide

theorem in1203u_edges_idx : ∀ x ∈ op_2378_petersen_edges, ∃ i : Fin 15, in1203u_E i = x := by decide

theorem in1203u_C_proper : ∀ i j : Fin 15, i ≠ j →
    in1203u_E i ∉ ({s(0,1), s(2,3)} : Finset (Sym2 (Fin 10))) →
    in1203u_E j ∉ ({s(0,1), s(2,3)} : Finset (Sym2 (Fin 10))) →
    (∃ v, v ∈ in1203u_E i ∧ v ∈ in1203u_E j) → in1203u_C i ≠ in1203u_C j := by decide

/-- Deleting the two edges s(0,1) and s(2,3) leaves a 3-edge-colourable graph, so the resistance of the witness is at most 2. -/
theorem op_2378_petersen_resistance_upper :
    ∃ s : Finset (Sym2 (Fin 10)), (↑s : Set (Sym2 (Fin 10))) ⊆ op_2378_petersen_graph.edgeSet ∧
      (op_2378_petersen_graph.deleteEdges (↑s)).lineGraph.Colorable 3 ∧ s.card = 2 := by
  have h1 := op_2378_petersen_graph_basic.1
  refine ⟨{s(0,1), s(2,3)}, ?_, ?_, by decide⟩
  · rw [h1]
    exact Finset.coe_subset.2 (by decide)
  · refine ⟨SimpleGraph.Coloring.mk (fun e => in1203u_col e.1) ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hadj
    have he := hx
    have hf := hy
    rw [SimpleGraph.edgeSet_deleteEdges, h1] at he hf
    obtain ⟨i, hi⟩ := in1203u_edges_idx _ he.1
    obtain ⟨j, hj⟩ := in1203u_edges_idx _ hf.1
    obtain ⟨hne, v, hv1, hv2⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
    show in1203u_col x ≠ in1203u_col y
    subst hi hj
    rw [in1203u_col_E, in1203u_col_E]
    refine in1203u_C_proper i j ?_ ?_ ?_ ⟨v, hv1, hv2⟩
    · rintro rfl
      exact hne rfl
    · exact_mod_cast he.2
    · exact_mod_cast hf.2
