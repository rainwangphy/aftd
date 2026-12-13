import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_cert_a_7

Topic: graphs   Node: ca1a3353d53f

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

Every vertex mask m with 114688 ≤ m < 131072 passes the closure certificate for the connectivity table of the 17-vertex remainder graph (the five-leaf bundle at root 2 removed from the minimum-target obstruction graph).
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem cA_114688 : chk 17 nbrA bitmapA 114688 11=true := by decide +kernel
theorem cA_116736 : chk 17 nbrA bitmapA 116736 11=true := by decide +kernel
theorem cA_118784 : chk 17 nbrA bitmapA 118784 11=true := by decide +kernel
theorem cA_120832 : chk 17 nbrA bitmapA 120832 11=true := by decide +kernel
theorem cA_122880 : chk 17 nbrA bitmapA 122880 11=true := by decide +kernel
theorem cA_124928 : chk 17 nbrA bitmapA 124928 11=true := by decide +kernel
theorem cA_126976 : chk 17 nbrA bitmapA 126976 11=true := by decide +kernel
theorem cA_129024 : chk 17 nbrA bitmapA 129024 11=true := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_cert_a_7 : RemCut1619.chk 17 RemCut1619.nbrA RemCut1619.bitmapA 114688 14 = true := (RemCut1619.chk_join _ _ _ 114688 13 (RemCut1619.chk_join _ _ _ 114688 12 (RemCut1619.chk_join _ _ _ 114688 11 RemCut1619.cA_114688 RemCut1619.cA_116736) (RemCut1619.chk_join _ _ _ 118784 11 RemCut1619.cA_118784 RemCut1619.cA_120832)) (RemCut1619.chk_join _ _ _ 122880 12 (RemCut1619.chk_join _ _ _ 122880 11 RemCut1619.cA_122880 RemCut1619.cA_124928) (RemCut1619.chk_join _ _ _ 126976 11 RemCut1619.cA_126976 RemCut1619.cA_129024)))
