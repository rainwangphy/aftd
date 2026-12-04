import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# rooted_chain_weighted_count_counterexample

Topic: graphs   Node: 2b44e7a02c9e

Provenance: helper lemma. Counterexample to a proposed rooted comparison toward OP-2743, arXiv:2612.00029.

For the explicit rooted chain formed by a six-cycle, eighteen bridges and a terminal edge, its connected-set count plus three times its rooted count is smaller than the corresponding quantity for a seven-cycle and eighteen bridges.
-/

open CycleCut1491.Word
private noncomputable def in1503_counter_r : RootedGraph :=
  TerminalCore1491.along (first 6 (by omega)) 18
private noncomputable def in1503_counter_h : RootedGraph := close in1503_counter_r 2 (by omega)
private noncomputable def in1503_counter_p : RootedGraph :=
  TerminalCore1491.along (first 7 (by omega)) 18

theorem rooted_chain_weighted_count_counterexample :
    let R := TerminalCore1491.along (CycleCut1491.Word.first 6 (by omega)) 18
    let H := CycleCut1491.Word.close R 2 (by omega)
    let P := TerminalCore1491.along (CycleCut1491.Word.first 7 (by omega)) 18
    connected_vertex_subset_count H.graph + 3 * connected_vertex_subset_count_through H.graph H.root <
      connected_vertex_subset_count P.graph + 3 * connected_vertex_subset_count_through P.graph P.root := by
  change connected_vertex_subset_count in1503_counter_h.graph + 3 * connected_vertex_subset_count_through in1503_counter_h.graph in1503_counter_h.root < connected_vertex_subset_count in1503_counter_p.graph + 3 * connected_vertex_subset_count_through in1503_counter_p.graph in1503_counter_p.root
  have hRsig : signature in1503_counter_r = (490, 33) := by
    dsimp only [in1503_counter_r, TerminalCore1491.along]
    rw [fold_sig, first_sig, bridges]
    norm_num [endpoint, x, CycleCut1491.Word.delta]
  have hRroot : connected_vertex_subset_count_through in1503_counter_r.graph in1503_counter_r.root = 34 := by
    have h := congrArg Prod.snd hRsig
    change (connected_vertex_subset_count_through in1503_counter_r.graph in1503_counter_r.root : ℤ) - 1 = 33 at h
    omega
  have hPsig : signature in1503_counter_p = (610, 39) := by
    dsimp only [in1503_counter_p, TerminalCore1491.along]
    rw [fold_sig, first_sig, bridges]
    norm_num [endpoint, x, CycleCut1491.Word.delta]
  have hPtotal : (connected_vertex_subset_count in1503_counter_p.graph : ℤ) = 610 := by
    have h := congrArg Prod.fst hPsig
    exact h
  have hProot : connected_vertex_subset_count_through in1503_counter_p.graph in1503_counter_p.root = 40 := by
    have h := congrArg Prod.snd hPsig
    change (connected_vertex_subset_count_through in1503_counter_p.graph in1503_counter_p.root : ℤ) - 1 = 39 at h
    omega
  have hHtotal : (connected_vertex_subset_count in1503_counter_h.graph : ℤ) = 525 := by
    have h := graph_obj 6 2 (by omega) (by omega) (List.replicate 18 bridge)
    change (connected_vertex_subset_count in1503_counter_h.graph : ℤ) = _ at h
    rw [h]
    unfold obj
    rw [bridges]
    norm_num [endpoint, x, CycleCut1491.Word.delta, join]
  have hEroot : connected_vertex_subset_count_through (cut_end_gadget 2 (by omega))
      (⟨0, by omega⟩ : Fin 2) = 2 := by
    have h := (CycleCut1491.end_signature 2 (by omega)).2
    norm_num at h
    exact_mod_cast h
  have hHroot : connected_vertex_subset_count_through in1503_counter_h.graph in1503_counter_h.root = 68 := by
    change connected_vertex_subset_count_through
      (graph_glue_at_root in1503_counter_r.graph (cut_end_gadget 2 (by omega)) in1503_counter_r.root (⟨0, by omega⟩ : Fin 2))
      (Sum.inl in1503_counter_r.root) = 68
    rw [graph_glue_rooted_count_product, hRroot, hEroot]
  omega
