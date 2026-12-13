import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_4

Topic: graphs   Node: 664e0f1a0660

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 65536 ≤ m < 81920 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_65536 : chk 17 nbrA bitmapA 65536 11=true := by decide +kernel
theorem cA_67584 : chk 17 nbrA bitmapA 67584 11=true := by decide +kernel
theorem cA_69632 : chk 17 nbrA bitmapA 69632 11=true := by decide +kernel
theorem cA_71680 : chk 17 nbrA bitmapA 71680 11=true := by decide +kernel
theorem cA_73728 : chk 17 nbrA bitmapA 73728 11=true := by decide +kernel
theorem cA_75776 : chk 17 nbrA bitmapA 75776 11=true := by decide +kernel
theorem cA_77824 : chk 17 nbrA bitmapA 77824 11=true := by decide +kernel
theorem cA_79872 : chk 17 nbrA bitmapA 79872 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_4 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 65536 14 = true := (RemCut1619.chk_join _ _ _ 65536 13 (RemCut1619.chk_join _ _ _ 65536 12 (RemCut1619.chk_join _ _ _ 65536 11 RemCut1619.cA_65536 RemCut1619.cA_67584) (RemCut1619.chk_join _ _ _ 69632 11 RemCut1619.cA_69632 RemCut1619.cA_71680)) (RemCut1619.chk_join _ _ _ 73728 12 (RemCut1619.chk_join _ _ _ 73728 11 RemCut1619.cA_73728 RemCut1619.cA_75776) (RemCut1619.chk_join _ _ _ 77824 11 RemCut1619.cA_77824 RemCut1619.cA_79872)))
