import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_b_3

Topic: graphs   Node: c7d254391c07

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 49152 ≤ m < 65536 passes the closure certificate for the connectivity table of the 16-vertex remainder graph (the six-leaf bundle at root 4 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cB_49152 : chk 16 nbrB bitmapB 49152 11=true := by decide +kernel
theorem cB_51200 : chk 16 nbrB bitmapB 51200 11=true := by decide +kernel
theorem cB_53248 : chk 16 nbrB bitmapB 53248 11=true := by decide +kernel
theorem cB_55296 : chk 16 nbrB bitmapB 55296 11=true := by decide +kernel
theorem cB_57344 : chk 16 nbrB bitmapB 57344 11=true := by decide +kernel
theorem cB_59392 : chk 16 nbrB bitmapB 59392 11=true := by decide +kernel
theorem cB_61440 : chk 16 nbrB bitmapB 61440 11=true := by decide +kernel
theorem cB_63488 : chk 16 nbrB bitmapB 63488 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_b_3 : RemCut1619.chk 16 RemCut1619.nbrB RemCut1619.bitmapB 49152 14 = true := (RemCut1619.chk_join _ _ _ 49152 13 (RemCut1619.chk_join _ _ _ 49152 12 (RemCut1619.chk_join _ _ _ 49152 11 RemCut1619.cB_49152 RemCut1619.cB_51200) (RemCut1619.chk_join _ _ _ 53248 11 RemCut1619.cB_53248 RemCut1619.cB_55296)) (RemCut1619.chk_join _ _ _ 57344 12 (RemCut1619.chk_join _ _ _ 57344 11 RemCut1619.cB_57344 RemCut1619.cB_59392) (RemCut1619.chk_join _ _ _ 61440 11 RemCut1619.cB_61440 RemCut1619.cB_63488)))
