import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_6

Topic: graphs   Node: c0167cb4c871

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 98304 ≤ m < 114688 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_98304 : chk 17 nbrA bitmapA 98304 11=true := by decide +kernel
theorem cA_100352 : chk 17 nbrA bitmapA 100352 11=true := by decide +kernel
theorem cA_102400 : chk 17 nbrA bitmapA 102400 11=true := by decide +kernel
theorem cA_104448 : chk 17 nbrA bitmapA 104448 11=true := by decide +kernel
theorem cA_106496 : chk 17 nbrA bitmapA 106496 11=true := by decide +kernel
theorem cA_108544 : chk 17 nbrA bitmapA 108544 11=true := by decide +kernel
theorem cA_110592 : chk 17 nbrA bitmapA 110592 11=true := by decide +kernel
theorem cA_112640 : chk 17 nbrA bitmapA 112640 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_6 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 98304 14 = true := (RemCut1619.chk_join _ _ _ 98304 13 (RemCut1619.chk_join _ _ _ 98304 12 (RemCut1619.chk_join _ _ _ 98304 11 RemCut1619.cA_98304 RemCut1619.cA_100352) (RemCut1619.chk_join _ _ _ 102400 11 RemCut1619.cA_102400 RemCut1619.cA_104448)) (RemCut1619.chk_join _ _ _ 106496 12 (RemCut1619.chk_join _ _ _ 106496 11 RemCut1619.cA_106496 RemCut1619.cA_108544) (RemCut1619.chk_join _ _ _ 110592 11 RemCut1619.cA_110592 RemCut1619.cA_112640)))
