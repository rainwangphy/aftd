import AFTD.Prelude
import AFTD.Kb.Tcs.ConnectedMaskTableRootedCount
import AFTD.Kb.Tcs.CutThreeEarSubdivisionCore
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThrough
import AFTD.Kb.Tcs.CutVertexMinimumTargetObstructionGraph

/-!
# cut_vertex_minimum_target_obstruction_remainder_tally_a

Topic: graphs   Node: 2600ebac112b

Provenance: helper lemma. helper for cut_vertex_minimum_target_obstruction_remainder_counts (a test of the minimum-root target rule toward arXiv:2612.00029, Conjecture 1); values independently enumerated in AFTD experiment 52654

The packed table counts of connected vertex masks of the 17-vertex remainder graph through the removed bundle's root and through each of the four leaves 7, 8, 9, 10 of the smallest bundle.
-/

section
namespace RemCut1619
open CoreCut1491
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
theorem tA_2 : packed 4 0 bitmapA 17=9894 := by decide +kernel
theorem tA_7 : packed 128 0 bitmapA 17=9905 := by decide +kernel
theorem tA_8 : packed 256 0 bitmapA 17=9905 := by decide +kernel
theorem tA_9 : packed 512 0 bitmapA 17=9905 := by decide +kernel
theorem tA_10 : packed 1024 0 bitmapA 17=9905 := by decide +kernel
end RemCut1619
end

theorem cut_vertex_minimum_target_obstruction_remainder_tally_a :
  CoreCut1491.packed 4 0 RemCut1619.bitmapA 17 = 9894 ∧
  CoreCut1491.packed 128 0 RemCut1619.bitmapA 17 = 9905 ∧
  CoreCut1491.packed 256 0 RemCut1619.bitmapA 17 = 9905 ∧
  CoreCut1491.packed 512 0 RemCut1619.bitmapA 17 = 9905 ∧
  CoreCut1491.packed 1024 0 RemCut1619.bitmapA 17 = 9905 := ⟨RemCut1619.tA_2, RemCut1619.tA_7, RemCut1619.tA_8, RemCut1619.tA_9, RemCut1619.tA_10⟩
