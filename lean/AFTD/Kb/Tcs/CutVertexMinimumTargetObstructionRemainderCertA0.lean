import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_0

Topic: graphs   Node: 66b1e9ec0561

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 0 ≤ m < 16384 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_0 : chk 17 nbrA bitmapA 0 11=true := by decide +kernel
theorem cA_2048 : chk 17 nbrA bitmapA 2048 11=true := by decide +kernel
theorem cA_4096 : chk 17 nbrA bitmapA 4096 11=true := by decide +kernel
theorem cA_6144 : chk 17 nbrA bitmapA 6144 11=true := by decide +kernel
theorem cA_8192 : chk 17 nbrA bitmapA 8192 11=true := by decide +kernel
theorem cA_10240 : chk 17 nbrA bitmapA 10240 11=true := by decide +kernel
theorem cA_12288 : chk 17 nbrA bitmapA 12288 11=true := by decide +kernel
theorem cA_14336 : chk 17 nbrA bitmapA 14336 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_0 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 0 14 = true := (RemCut1619.chk_join _ _ _ 0 13 (RemCut1619.chk_join _ _ _ 0 12 (RemCut1619.chk_join _ _ _ 0 11 RemCut1619.cA_0 RemCut1619.cA_2048) (RemCut1619.chk_join _ _ _ 4096 11 RemCut1619.cA_4096 RemCut1619.cA_6144)) (RemCut1619.chk_join _ _ _ 8192 12 (RemCut1619.chk_join _ _ _ 8192 11 RemCut1619.cA_8192 RemCut1619.cA_10240) (RemCut1619.chk_join _ _ _ 12288 11 RemCut1619.cA_12288 RemCut1619.cA_14336)))
