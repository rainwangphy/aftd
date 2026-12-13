import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_5

Topic: graphs   Node: 551436aaaf96

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 81920 ≤ m < 98304 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_81920 : chk 17 nbrA bitmapA 81920 11=true := by decide +kernel
theorem cA_83968 : chk 17 nbrA bitmapA 83968 11=true := by decide +kernel
theorem cA_86016 : chk 17 nbrA bitmapA 86016 11=true := by decide +kernel
theorem cA_88064 : chk 17 nbrA bitmapA 88064 11=true := by decide +kernel
theorem cA_90112 : chk 17 nbrA bitmapA 90112 11=true := by decide +kernel
theorem cA_92160 : chk 17 nbrA bitmapA 92160 11=true := by decide +kernel
theorem cA_94208 : chk 17 nbrA bitmapA 94208 11=true := by decide +kernel
theorem cA_96256 : chk 17 nbrA bitmapA 96256 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_5 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 81920 14 = true := (RemCut1619.chk_join _ _ _ 81920 13 (RemCut1619.chk_join _ _ _ 81920 12 (RemCut1619.chk_join _ _ _ 81920 11 RemCut1619.cA_81920 RemCut1619.cA_83968) (RemCut1619.chk_join _ _ _ 86016 11 RemCut1619.cA_86016 RemCut1619.cA_88064)) (RemCut1619.chk_join _ _ _ 90112 12 (RemCut1619.chk_join _ _ _ 90112 11 RemCut1619.cA_90112 RemCut1619.cA_92160) (RemCut1619.chk_join _ _ _ 94208 11 RemCut1619.cA_94208 RemCut1619.cA_96256)))
