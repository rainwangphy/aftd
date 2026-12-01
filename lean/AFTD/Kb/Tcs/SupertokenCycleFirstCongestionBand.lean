import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraphTwoFullSitesRouting
import AFTD.Kb.Tcs.SupertokenCycleTwoFullSitesGeometry
import AFTD.Kb.Tcs.SupertokenCycleFirstBandJammedWalks
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_first_congestion_band

Topic: graphs   Node: 38c81101adbc

Provenance: original. Related work: Independent routing argument for Conjecture 4.5 of arXiv:2611.06275 (OP-1169).

On every cycle of length 2m+1 with m at least three, at every capacity s at least two and token count satisfying 2s ≤ k ≤ 3s−3, the diameter of the labelled capacity-s supertoken graph is exactly km+1.
-/

theorem supertoken_cycle_first_congestion_band (m s k : ℕ) (hm : 3 ≤ m) (hs : 2 ≤ s)
    (hk : 2*s ≤ k) (hk' : k+3 ≤ 3*s) :
    (supertoken_graph (SimpleGraph.cycleGraph (2*m+1)) k s).diam = k*m+1 := by
  classical
  let G := SimpleGraph.cycleGraph (2*m+1)
  let H := supertoken_graph G k s
  obtain ⟨hD,hG,hO⟩ := supertoken_cycle_two_full_sites_geometry m hm
  have upper (x y : {f : Fin k → Fin (2*m+1) // ∀ v, (Finset.univ.filter (fun i => f i = v)).card ≤ s}) :
      ∃ p : H.Walk x y, p.length ≤ k*m+1 :=
    supertoken_graph_two_full_sites_routing G (SimpleGraph.cycleGraph_connected (n := 2*m)) hs hk' hD hG hO x y
  have ed : H.ediam ≤ ((k*m+1:ℕ):ℕ∞) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    obtain ⟨p,hp⟩ := upper x y
    exact (SimpleGraph.edist_le p).trans (by exact_mod_cast hp)
  have fin : H.ediam ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) ed
  change H.diam = _
  apply le_antisymm
  · exact ENat.toNat_le_toNat ed (ENat.natCast_ne_top _)
  · obtain ⟨x,y,hxy⟩ := supertoken_cycle_first_band_jammed_walks m s k hm hs hk (by omega)
    obtain ⟨p,_⟩ := upper x y
    obtain ⟨w,hw⟩ := p.reachable.exists_walk_length_eq_dist
    exact (hw ▸ hxy w).trans (SimpleGraph.dist_le_diam fin)
