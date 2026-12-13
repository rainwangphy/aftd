import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_tally_b

Topic: graphs   Node: 0999100833ce

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

The packed table counts of connected vertex masks of the 16-vertex remainder graph through the removed bundle's root and through each of the four leaves 7, 8, 9, 10 of the smallest bundle.
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem tB_4 : packed 16 0 bitmapB 16=5030 := by decide +kernel
theorem tB_7 : packed 128 0 bitmapB 16=5041 := by decide +kernel
theorem tB_8 : packed 256 0 bitmapB 16=5041 := by decide +kernel
theorem tB_9 : packed 512 0 bitmapB 16=5041 := by decide +kernel
theorem tB_10 : packed 1024 0 bitmapB 16=5041 := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_tally_b :
  CoreCut1491.packed 16 0 RemCut1619.bitmapB 16 = 5030 ∧
  CoreCut1491.packed 128 0 RemCut1619.bitmapB 16 = 5041 ∧
  CoreCut1491.packed 256 0 RemCut1619.bitmapB 16 = 5041 ∧
  CoreCut1491.packed 512 0 RemCut1619.bitmapB 16 = 5041 ∧
  CoreCut1491.packed 1024 0 RemCut1619.bitmapB 16 = 5041 := ⟨RemCut1619.tB_4, RemCut1619.tB_7, RemCut1619.tB_8, RemCut1619.tB_9, RemCut1619.tB_10⟩
