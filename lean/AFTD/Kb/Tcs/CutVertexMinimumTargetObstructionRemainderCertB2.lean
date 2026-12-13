import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_b_2

Topic: graphs   Node: 91309ac18079

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 32768 ≤ m < 49152 passes the closure certificate for the connectivity table of the 16-vertex remainder graph (the six-leaf bundle at root 4 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cB_32768 : chk 16 nbrB bitmapB 32768 11=true := by decide +kernel
theorem cB_34816 : chk 16 nbrB bitmapB 34816 11=true := by decide +kernel
theorem cB_36864 : chk 16 nbrB bitmapB 36864 11=true := by decide +kernel
theorem cB_38912 : chk 16 nbrB bitmapB 38912 11=true := by decide +kernel
theorem cB_40960 : chk 16 nbrB bitmapB 40960 11=true := by decide +kernel
theorem cB_43008 : chk 16 nbrB bitmapB 43008 11=true := by decide +kernel
theorem cB_45056 : chk 16 nbrB bitmapB 45056 11=true := by decide +kernel
theorem cB_47104 : chk 16 nbrB bitmapB 47104 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_b_2 : RemCut1619.chk 16 RemCut1619.nbrB RemCut1619.bitmapB 32768 14 = true := (RemCut1619.chk_join _ _ _ 32768 13 (RemCut1619.chk_join _ _ _ 32768 12 (RemCut1619.chk_join _ _ _ 32768 11 RemCut1619.cB_32768 RemCut1619.cB_34816) (RemCut1619.chk_join _ _ _ 36864 11 RemCut1619.cB_36864 RemCut1619.cB_38912)) (RemCut1619.chk_join _ _ _ 40960 12 (RemCut1619.chk_join _ _ _ 40960 11 RemCut1619.cB_40960 RemCut1619.cB_43008) (RemCut1619.chk_join _ _ _ 45056 11 RemCut1619.cB_45056 RemCut1619.cB_47104)))
