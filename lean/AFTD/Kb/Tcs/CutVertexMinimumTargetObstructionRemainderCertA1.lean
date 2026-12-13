import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_1

Topic: graphs   Node: fa21bbbd3de7

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 16384 ≤ m < 32768 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_16384 : chk 17 nbrA bitmapA 16384 11=true := by decide +kernel
theorem cA_18432 : chk 17 nbrA bitmapA 18432 11=true := by decide +kernel
theorem cA_20480 : chk 17 nbrA bitmapA 20480 11=true := by decide +kernel
theorem cA_22528 : chk 17 nbrA bitmapA 22528 11=true := by decide +kernel
theorem cA_24576 : chk 17 nbrA bitmapA 24576 11=true := by decide +kernel
theorem cA_26624 : chk 17 nbrA bitmapA 26624 11=true := by decide +kernel
theorem cA_28672 : chk 17 nbrA bitmapA 28672 11=true := by decide +kernel
theorem cA_30720 : chk 17 nbrA bitmapA 30720 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_1 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 16384 14 = true := (RemCut1619.chk_join _ _ _ 16384 13 (RemCut1619.chk_join _ _ _ 16384 12 (RemCut1619.chk_join _ _ _ 16384 11 RemCut1619.cA_16384 RemCut1619.cA_18432) (RemCut1619.chk_join _ _ _ 20480 11 RemCut1619.cA_20480 RemCut1619.cA_22528)) (RemCut1619.chk_join _ _ _ 24576 12 (RemCut1619.chk_join _ _ _ 24576 11 RemCut1619.cA_24576 RemCut1619.cA_26624) (RemCut1619.chk_join _ _ _ 28672 11 RemCut1619.cA_28672 RemCut1619.cA_30720)))
