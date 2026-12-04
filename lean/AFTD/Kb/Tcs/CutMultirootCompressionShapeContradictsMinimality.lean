import AFTD.Prelude
import AFTD.Kb.Tcs.CutMultirootTerminalBlockCompressionArbitraryExterior
import AFTD.Kb.Tcs.CutStrictCompetitorTransfersToFin
import AFTD.Kb.Tcs.CutMultirootCoreWithTerminalPaths
import AFTD.Kb.Tcs.CutVertexCount
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutAntipodalBlockPathHasStrictAdmissibleCompetitor
import AFTD.Kb.Tcs.ConnectedVertexSubsetCount

/-!
# cut_multiroot_compression_shape_contradicts_minimality

Topic: graphs   Node: f1703ee35202

Provenance: helper lemma. Terminal-block compression toward OP-2743, arXiv:2612.00029.

A connected induced-set minimizer cannot be isomorphic to a compressible two-connected core with at least two terminal arms and a valid exterior dominating their terminal excesses.
-/

theorem cut_multiroot_compression_shape_contradicts_minimality
    (n c : ℕ) (G : SimpleGraph (Fin n)) (hcut : cut_vertex_count G = c)
    (hmin : ∀ H : SimpleGraph (Fin n), H.Connected → cut_vertex_count H = c →
      connected_vertex_subset_count G ≤ connected_vertex_subset_count H)
    (k : ℕ) (B : SimpleGraph (Fin k)) (u : Fin k) (ps : List (TerminalCore1491.Branch k))
    (A : CycleCut1491.Word.RootedGraph) (hB : B.Connected)
    (hdel : ∀ v : Fin k, (B.induce ({v}ᶜ : Set (Fin k))).Connected)
    (hA : CycleCut1491.Word.valid A) (hm : 2 ≤ ps.length) (hk : ps.length + 1 ≤ k)
    (hn : (ps.map TerminalCore1491.Branch.site).Nodup) (hu : u ∉ ps.map TerminalCore1491.Branch.site)
    (hdom : ∀ p ∈ ps, p.size.choose 2 + 1 ≤ connected_vertex_subset_count_through A.graph A.root)
    (e : G ≃g (cut_multiroot_core_with_terminal_paths B u ps A 0).graph) : False := by
  obtain ⟨hb, hT, hC, hcard, hcount, hN⟩ :=
    cut_multiroot_terminal_block_compression_arbitrary_exterior B u ps A 0
      hB hdel hA hm hk hn hu hdom
  let T := cut_multiroot_core_with_terminal_paths B u ps A 0
  let C := CycleCut1491.Word.close (TerminalCore1491.along A (TerminalCore1491.span 0 ps)) (TerminalCore1491.bigger ps) hb
  obtain ⟨H, hH, hcuts, hlt⟩ :=
    cut_strict_competitor_transfers_to_fin G T C e hC hcard hcount hN
  exact (not_lt_of_ge (hmin H hH (hcuts.trans hcut))) hlt
