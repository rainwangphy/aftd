import AFTD.Prelude
import AFTD.Kb.Tcs.CutVertexCountInvariantUnderIsomorphism
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountIso
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V

/-!
# cut_strict_competitor_transfers_to_fin

Topic: graphs   Node: aa7e525a7638

Provenance: helper lemma. Local block reductions for arXiv:2612.00029, Conjecture 1, sections 8.3 and 8.4.

Any strict competitor on a finite rooted graph transfers to a competitor on the original Fin n labels with the same cut count and strict objective improvement.
-/

section
namespace CutFlower1491
open CycleCut1491 CycleCut1491.Word
theorem transfer_competitor {n : ℕ} (G : SimpleGraph (Fin n)) (T C : RootedGraph) (e : G ≃g T.graph)
    (hC : C.graph.Connected) (hcard : Fintype.card C.V=Fintype.card T.V)
    (hcut : cut_vertex_count C.graph=cut_vertex_count T.graph)
    (hN : connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ cut_vertex_count H=cut_vertex_count G ∧
      connected_vertex_subset_count H < connected_vertex_subset_count G := by
  classical
  let f := Fintype.equivOfCardEq (α:=C.V) (β:=Fin n) (hcard.trans (Fintype.card_congr e.toEquiv).symm)
  let H := C.graph.map f
  let iso : C.graph ≃g H := SimpleGraph.Iso.map f C.graph
  exact ⟨H,iso.connected_iff.mp hC,(cut_iso _ _ iso).symm.trans (hcut.trans (cut_iso _ _ e).symm),by
    rw [←connected_vertex_subset_count_iso _ _ iso,connected_vertex_subset_count_iso _ _ e]; exact hN⟩
end CutFlower1491
end

theorem cut_strict_competitor_transfers_to_fin {n : ℕ} (G : SimpleGraph (Fin n)) (T C : CycleCut1491.Word.RootedGraph) (e : G ≃g T.graph)
    (hC : C.graph.Connected) (hcard : Fintype.card C.V=Fintype.card T.V)
    (hcut : cut_vertex_count C.graph=cut_vertex_count T.graph)
    (hN : connected_vertex_subset_count C.graph < connected_vertex_subset_count T.graph) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ cut_vertex_count H=cut_vertex_count G ∧
      connected_vertex_subset_count H < connected_vertex_subset_count G := by exact CutFlower1491.transfer_competitor G T C e hC hcard hcut hN
