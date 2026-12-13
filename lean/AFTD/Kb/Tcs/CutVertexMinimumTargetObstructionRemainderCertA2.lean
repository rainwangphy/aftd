import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_2

Topic: graphs   Node: 7bc9f5980b35

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 32768 ≤ m < 49152 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_32768 : chk 17 nbrA bitmapA 32768 11=true := by decide +kernel
theorem cA_34816 : chk 17 nbrA bitmapA 34816 11=true := by decide +kernel
theorem cA_36864 : chk 17 nbrA bitmapA 36864 11=true := by decide +kernel
theorem cA_38912 : chk 17 nbrA bitmapA 38912 11=true := by decide +kernel
theorem cA_40960 : chk 17 nbrA bitmapA 40960 11=true := by decide +kernel
theorem cA_43008 : chk 17 nbrA bitmapA 43008 11=true := by decide +kernel
theorem cA_45056 : chk 17 nbrA bitmapA 45056 11=true := by decide +kernel
theorem cA_47104 : chk 17 nbrA bitmapA 47104 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_2 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 32768 14 = true := (RemCut1619.chk_join _ _ _ 32768 13 (RemCut1619.chk_join _ _ _ 32768 12 (RemCut1619.chk_join _ _ _ 32768 11 RemCut1619.cA_32768 RemCut1619.cA_34816) (RemCut1619.chk_join _ _ _ 36864 11 RemCut1619.cA_36864 RemCut1619.cA_38912)) (RemCut1619.chk_join _ _ _ 40960 12 (RemCut1619.chk_join _ _ _ 40960 11 RemCut1619.cA_40960 RemCut1619.cA_43008) (RemCut1619.chk_join _ _ _ 45056 11 RemCut1619.cA_45056 RemCut1619.cA_47104)))
