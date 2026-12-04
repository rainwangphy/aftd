import AFTD.Prelude
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.GraphGlueRootedCountProduct
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.GraphGlueAtRoot
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.CutChainOneBeadConnectedSetFormula

/-!
# rooted_chain_weighted_count_counterexample_family

Topic: graphs   Node: ca8182394d3d

Provenance: helper lemma. Counterexample family to a proposed rooted comparison toward OP-2743, arXiv:2612.00029.

For each l at least 18, the rooted chain formed by a six-cycle, l bridges and a terminal edge has smaller N+3h than the terminal prefix formed from a seven-cycle and l bridges, where N is the number of connected vertex sets and h the number through the root.
-/

open CycleCut1491.Word
private noncomputable def in1503_family_r (l : ℕ) : RootedGraph :=
  TerminalCore1491.along (first 6 (by omega)) l
private noncomputable def in1503_family_h (l : ℕ) : RootedGraph := close (in1503_family_r l) 2 (by omega)
private noncomputable def in1503_family_p (l : ℕ) : RootedGraph :=
  TerminalCore1491.along (first 7 (by omega)) l

theorem rooted_chain_weighted_count_counterexample_family (l : ℕ) (hl : 18 ≤ l) :
    let R := TerminalCore1491.along (CycleCut1491.Word.first 6 (by omega)) l
    let H := CycleCut1491.Word.close R 2 (by omega)
    let P := TerminalCore1491.along (CycleCut1491.Word.first 7 (by omega)) l
    connected_vertex_subset_count H.graph + 3 * connected_vertex_subset_count_through H.graph H.root <
      connected_vertex_subset_count P.graph + 3 * connected_vertex_subset_count_through P.graph P.root := by
  change connected_vertex_subset_count (in1503_family_h l).graph + 3 * connected_vertex_subset_count_through (in1503_family_h l).graph (in1503_family_h l).root < connected_vertex_subset_count (in1503_family_p l).graph + 3 * connected_vertex_subset_count_through (in1503_family_p l).graph (in1503_family_p l).root
  have hRsig : signature (in1503_family_r l) = ((31 : ℤ) + l * 17 + (l : ℤ) * (l - 1) / 2, (15 : ℤ) + l) := by
    dsimp only [in1503_family_r, TerminalCore1491.along]
    rw [fold_sig, first_sig, bridges]
    norm_num [endpoint, x, CycleCut1491.Word.delta]
  have hPsig : signature (in1503_family_p l) = ((43 : ℤ) + l * 23 + (l : ℤ) * (l - 1) / 2, (21 : ℤ) + l) := by
    dsimp only [in1503_family_p, TerminalCore1491.along]
    rw [fold_sig, first_sig, bridges]
    norm_num [endpoint, x, CycleCut1491.Word.delta]
  have hRroot : (connected_vertex_subset_count_through (in1503_family_r l).graph (in1503_family_r l).root : ℤ) = 16 + l := by
    have h := congrArg Prod.snd hRsig
    change (connected_vertex_subset_count_through (in1503_family_r l).graph (in1503_family_r l).root : ℤ) - 1 = _ at h
    omega
  have hPtotal : (connected_vertex_subset_count (in1503_family_p l).graph : ℤ) = 43 + l * 23 + (l : ℤ) * (l - 1) / 2 := congrArg Prod.fst hPsig
  have hProot : (connected_vertex_subset_count_through (in1503_family_p l).graph (in1503_family_p l).root : ℤ) = 22 + l := by
    have h := congrArg Prod.snd hPsig
    change (connected_vertex_subset_count_through (in1503_family_p l).graph (in1503_family_p l).root : ℤ) - 1 = _ at h
    omega
  have hHtotal : (connected_vertex_subset_count (in1503_family_h l).graph : ℤ) =
      31 + l * 17 + (l : ℤ) * (l - 1) / 2 + 1 + 15 + l + 1 := by
    have h := graph_obj 6 2 (by omega) (by omega) (List.replicate l bridge)
    change (connected_vertex_subset_count (in1503_family_h l).graph : ℤ) = _ at h
    rw [h]
    unfold obj
    rw [bridges]
    norm_num [endpoint, x, CycleCut1491.Word.delta, join] <;> ring
  have hEroot : connected_vertex_subset_count_through (cut_end_gadget 2 (by omega))
      (⟨0, by omega⟩ : Fin 2) = 2 := by
    have h := (CycleCut1491.end_signature 2 (by omega)).2
    norm_num at h
    exact_mod_cast h
  have hHroot : (connected_vertex_subset_count_through (in1503_family_h l).graph (in1503_family_h l).root : ℤ) = 2 * (16 + l) := by
    change (connected_vertex_subset_count_through
      (graph_glue_at_root (in1503_family_r l).graph (cut_end_gadget 2 (by omega)) (in1503_family_r l).root (⟨0, by omega⟩ : Fin 2))
      (Sum.inl (in1503_family_r l).root) : ℤ) = _
    rw [graph_glue_rooted_count_product, hEroot, Nat.cast_mul, hRroot]
    norm_num <;> ring
  have hi : (connected_vertex_subset_count (in1503_family_h l).graph : ℤ) +
      3 * (connected_vertex_subset_count_through (in1503_family_h l).graph (in1503_family_h l).root : ℤ) <
      (connected_vertex_subset_count (in1503_family_p l).graph : ℤ) +
      3 * (connected_vertex_subset_count_through (in1503_family_p l).graph (in1503_family_p l).root : ℤ) := by
    rw [hHtotal, hHroot, hPtotal, hProot]
    have hli : (18 : ℤ) ≤ l := by exact_mod_cast hl
    omega
  exact_mod_cast hi
