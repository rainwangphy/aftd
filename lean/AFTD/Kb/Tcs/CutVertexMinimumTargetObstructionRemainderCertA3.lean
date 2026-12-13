import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_3

Topic: graphs   Node: 0c378bc12bf1

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 49152 ≤ m < 65536 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_49152 : chk 17 nbrA bitmapA 49152 11=true := by decide +kernel
theorem cA_51200 : chk 17 nbrA bitmapA 51200 11=true := by decide +kernel
theorem cA_53248 : chk 17 nbrA bitmapA 53248 11=true := by decide +kernel
theorem cA_55296 : chk 17 nbrA bitmapA 55296 11=true := by decide +kernel
theorem cA_57344 : chk 17 nbrA bitmapA 57344 11=true := by decide +kernel
theorem cA_59392 : chk 17 nbrA bitmapA 59392 11=true := by decide +kernel
theorem cA_61440 : chk 17 nbrA bitmapA 61440 11=true := by decide +kernel
theorem cA_63488 : chk 17 nbrA bitmapA 63488 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_3 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 49152 14 = true := (RemCut1619.chk_join _ _ _ 49152 13 (RemCut1619.chk_join _ _ _ 49152 12 (RemCut1619.chk_join _ _ _ 49152 11 RemCut1619.cA_49152 RemCut1619.cA_51200) (RemCut1619.chk_join _ _ _ 53248 11 RemCut1619.cA_53248 RemCut1619.cA_55296)) (RemCut1619.chk_join _ _ _ 57344 12 (RemCut1619.chk_join _ _ _ 57344 11 RemCut1619.cA_57344 RemCut1619.cA_59392) (RemCut1619.chk_join _ _ _ 61440 11 RemCut1619.cA_61440 RemCut1619.cA_63488)))
