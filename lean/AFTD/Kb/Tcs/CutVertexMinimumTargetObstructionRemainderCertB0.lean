import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_b_0

Topic: graphs   Node: 6090adf8660d

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 0 ≤ m < 16384 passes the closure certificate for the connectivity table of the 16-vertex remainder graph (the six-leaf bundle at root 4 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cB_0 : chk 16 nbrB bitmapB 0 11=true := by decide +kernel
theorem cB_2048 : chk 16 nbrB bitmapB 2048 11=true := by decide +kernel
theorem cB_4096 : chk 16 nbrB bitmapB 4096 11=true := by decide +kernel
theorem cB_6144 : chk 16 nbrB bitmapB 6144 11=true := by decide +kernel
theorem cB_8192 : chk 16 nbrB bitmapB 8192 11=true := by decide +kernel
theorem cB_10240 : chk 16 nbrB bitmapB 10240 11=true := by decide +kernel
theorem cB_12288 : chk 16 nbrB bitmapB 12288 11=true := by decide +kernel
theorem cB_14336 : chk 16 nbrB bitmapB 14336 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_b_0 : RemCut1619.chk 16 RemCut1619.nbrB RemCut1619.bitmapB 0 14 = true := (RemCut1619.chk_join _ _ _ 0 13 (RemCut1619.chk_join _ _ _ 0 12 (RemCut1619.chk_join _ _ _ 0 11 RemCut1619.cB_0 RemCut1619.cB_2048) (RemCut1619.chk_join _ _ _ 4096 11 RemCut1619.cB_4096 RemCut1619.cB_6144)) (RemCut1619.chk_join _ _ _ 8192 12 (RemCut1619.chk_join _ _ _ 8192 11 RemCut1619.cB_8192 RemCut1619.cB_10240) (RemCut1619.chk_join _ _ _ 12288 11 RemCut1619.cB_12288 RemCut1619.cB_14336)))
