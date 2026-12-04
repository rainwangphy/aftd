import AFTD.Prelude
import AFTD.Kb.Tcs.CutThreeEarCoreSingleRootCounts
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughTwo

/-!
# cut_three_ear_core_two_root_counts

Topic: graphs   Node: 4fd46b2d2f87

Provenance: helper lemma. Branch reduction for arXiv:2612.00029, Conjecture 1, section 8.4. Core data independently enumerated in AFTD experiments 49543, 49544 and 49567.

Exact two-root connected-set counts for any vertex of the core together with any one of its three ear midpoints.
-/

section
namespace CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
theorem tally_9 : tally 9 0 15=1312 := by rw [tally_packed]; decide +kernel
theorem tally_10 : tally 10 0 15=1312 := by rw [tally_packed]; decide +kernel
theorem tally_12 : tally 12 0 15=1280 := by rw [tally_packed]; decide +kernel
theorem tally_17 : tally 17 0 15=1280 := by rw [tally_packed]; decide +kernel
theorem tally_18 : tally 18 0 15=1312 := by rw [tally_packed]; decide +kernel
theorem tally_20 : tally 20 0 15=1312 := by rw [tally_packed]; decide +kernel
theorem tally_24 : tally 24 0 15=752 := by rw [tally_packed]; decide +kernel
theorem tally_33 : tally 33 0 15=1312 := by rw [tally_packed]; decide +kernel
theorem tally_34 : tally 34 0 15=1280 := by rw [tally_packed]; decide +kernel
theorem tally_36 : tally 36 0 15=1312 := by rw [tally_packed]; decide +kernel
theorem tally_40 : tally 40 0 15=752 := by rw [tally_packed]; decide +kernel
theorem tally_48 : tally 48 0 15=752 := by rw [tally_packed]; decide +kernel
theorem tally_72 : tally 72 0 15=960 := by rw [tally_packed]; decide +kernel
theorem tally_80 : tally 80 0 15=1000 := by rw [tally_packed]; decide +kernel
theorem tally_96 : tally 96 0 15=1000 := by rw [tally_packed]; decide +kernel
theorem tally_136 : tally 136 0 15=1000 := by rw [tally_packed]; decide +kernel
theorem tally_144 : tally 144 0 15=960 := by rw [tally_packed]; decide +kernel
theorem tally_160 : tally 160 0 15=1000 := by rw [tally_packed]; decide +kernel
theorem tally_264 : tally 264 0 15=1000 := by rw [tally_packed]; decide +kernel
theorem tally_272 : tally 272 0 15=1000 := by rw [tally_packed]; decide +kernel
theorem tally_288 : tally 288 0 15=960 := by rw [tally_packed]; decide +kernel
theorem tally_520 : tally 520 0 15=1170 := by rw [tally_packed]; decide +kernel
theorem tally_528 : tally 528 0 15=880 := by rw [tally_packed]; decide +kernel
theorem tally_544 : tally 544 0 15=896 := by rw [tally_packed]; decide +kernel
theorem tally_1032 : tally 1032 0 15=1170 := by rw [tally_packed]; decide +kernel
theorem tally_1040 : tally 1040 0 15=896 := by rw [tally_packed]; decide +kernel
theorem tally_1056 : tally 1056 0 15=880 := by rw [tally_packed]; decide +kernel
theorem tally_2056 : tally 2056 0 15=896 := by rw [tally_packed]; decide +kernel
theorem tally_2064 : tally 2064 0 15=1170 := by rw [tally_packed]; decide +kernel
theorem tally_2080 : tally 2080 0 15=880 := by rw [tally_packed]; decide +kernel
theorem tally_4104 : tally 4104 0 15=880 := by rw [tally_packed]; decide +kernel
theorem tally_4112 : tally 4112 0 15=1170 := by rw [tally_packed]; decide +kernel
theorem tally_4128 : tally 4128 0 15=896 := by rw [tally_packed]; decide +kernel
theorem tally_8200 : tally 8200 0 15=880 := by rw [tally_packed]; decide +kernel
theorem tally_8208 : tally 8208 0 15=896 := by rw [tally_packed]; decide +kernel
theorem tally_8224 : tally 8224 0 15=1170 := by rw [tally_packed]; decide +kernel
theorem tally_16392 : tally 16392 0 15=896 := by rw [tally_packed]; decide +kernel
theorem tally_16400 : tally 16400 0 15=880 := by rw [tally_packed]; decide +kernel
theorem tally_16416 : tally 16416 0 15=1170 := by rw [tally_packed]; decide +kernel
end CoreCut1491
end

theorem cut_three_ear_core_two_root_counts (t : Fin 3) (u : Fin 15) : connected_vertex_subset_count_through_two cut_three_ear_subdivision_core u ((![3,4,5] : Fin 3 → Fin 15) t)=(![![1312,1312,1280,1604,752,752,960,1000,1000,1170,1170,896,880,880,896],![1280,1312,1312,752,1604,752,1000,960,1000,880,896,1170,1170,896,880],![1312,1280,1312,752,752,1604,1000,1000,960,896,880,880,896,1170,1170]] : Fin 3 → Fin 15 → ℕ) t u := by
  rw [show connected_vertex_subset_count_through_two cut_three_ear_subdivision_core u ((![3,4,5] : Fin 3 → Fin 15) t)=CoreCut1491.tally (CoreCut1491.two u ((![3,4,5] : Fin 3 → Fin 15) t)) 0 15 from CoreCut1491.pair_value u _]
  fin_cases t <;> fin_cases u
  · exact CoreCut1491.tally_9
  · exact CoreCut1491.tally_10
  · exact CoreCut1491.tally_12
  · exact CoreCut1491.tally_8
  · exact CoreCut1491.tally_24
  · exact CoreCut1491.tally_40
  · exact CoreCut1491.tally_72
  · exact CoreCut1491.tally_136
  · exact CoreCut1491.tally_264
  · exact CoreCut1491.tally_520
  · exact CoreCut1491.tally_1032
  · exact CoreCut1491.tally_2056
  · exact CoreCut1491.tally_4104
  · exact CoreCut1491.tally_8200
  · exact CoreCut1491.tally_16392
  · exact CoreCut1491.tally_17
  · exact CoreCut1491.tally_18
  · exact CoreCut1491.tally_20
  · exact CoreCut1491.tally_24
  · exact CoreCut1491.tally_16
  · exact CoreCut1491.tally_48
  · exact CoreCut1491.tally_80
  · exact CoreCut1491.tally_144
  · exact CoreCut1491.tally_272
  · exact CoreCut1491.tally_528
  · exact CoreCut1491.tally_1040
  · exact CoreCut1491.tally_2064
  · exact CoreCut1491.tally_4112
  · exact CoreCut1491.tally_8208
  · exact CoreCut1491.tally_16400
  · exact CoreCut1491.tally_33
  · exact CoreCut1491.tally_34
  · exact CoreCut1491.tally_36
  · exact CoreCut1491.tally_40
  · exact CoreCut1491.tally_48
  · exact CoreCut1491.tally_32
  · exact CoreCut1491.tally_96
  · exact CoreCut1491.tally_160
  · exact CoreCut1491.tally_288
  · exact CoreCut1491.tally_544
  · exact CoreCut1491.tally_1056
  · exact CoreCut1491.tally_2080
  · exact CoreCut1491.tally_4128
  · exact CoreCut1491.tally_8224
  · exact CoreCut1491.tally_16416
