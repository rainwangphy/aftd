import AFTD.Prelude
import AFTD.Kb.Tcs.CutRootedBridgePrefixStructure
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutAntipodalBlockPathReducesToIndexedChain
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.CutEndGadget
import AFTD.Kb.Tcs.GraphGlueAtRoot

/-!
# cut_rooted_bridge_prefix_closed_by_edge_structure

Topic: graphs   Node: 8fe287ccd32e

Provenance: helper lemma. Rooted chain bookkeeping toward OP-2743, arXiv:2612.00029.

Closing an end gadget followed by l bridges with an edge, rooted at the new junction, is connected, has l nonroot cut vertices, and has a+l+1 vertices.
-/

open CycleCut1491 CycleCut1491.Word

theorem cut_rooted_bridge_prefix_closed_by_edge_structure (a l : ℕ) (ha : 2 ≤ a) :
    let R := TerminalCore1491.along (first a ha) l
    let H := close R 2 (by omega)
    H.graph.Connected ∧ away H = l ∧ Fintype.card H.V = a+l+1 := by
  classical
  let R := TerminalCore1491.along (first a ha) l
  let H := close R 2 (by omega)
  have hR : valid R ∧ away R = l ∧ Fintype.card R.V = a+l :=
    cut_rooted_bridge_prefix_structure a l ha
  have hc := path_cuts a 2 ha (by omega) (List.replicate l bridge)
  have hs := path_size a 2 ha (by omega) (List.replicate l bridge)
  have hHcon : H.graph.Connected := hc.1
  have hHcut : (cuts H.graph).card = l+1 := by
    have h := hc.2
    change (cuts H.graph).card = _ at h
    simpa using h
  have hHroot : H.root ∈ cuts H.graph := by
    have he := end_good 2 (by omega)
    have heq := glued_cuts R.graph (cut_end_gadget 2 (by omega)) R.root
      (⟨0, by omega⟩ : Fin 2) hR.1.1 he.1 hR.1.2
      ⟨⟨1, by omega⟩, by intro hh; have hv := congrArg Fin.val hh; norm_num at hv⟩ he.2
    change Sum.inl R.root ∈ cuts
      (graph_glue_at_root R.graph (cut_end_gadget 2 (by omega)) R.root (⟨0, by omega⟩ : Fin 2))
    rw [heq]
    exact (Finset.mem_map' Function.Embedding.inl).2 (Finset.mem_insert_self _ _)
  have hHaway : away H = l := by
    have h := Finset.card_erase_add_one hHroot
    change ((cuts H.graph).erase H.root).card = l
    omega
  have hHsize : Fintype.card H.V = a+l+1 := by
    change Fintype.card H.V + 1 = _ at hs
    simp only [List.length_replicate, mass_bridges] at hs
    omega
  exact ⟨hHcon, hHaway, hHsize⟩
