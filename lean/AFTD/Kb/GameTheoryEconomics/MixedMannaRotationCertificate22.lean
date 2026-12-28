import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaRotationCertificate01
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_rotation_certificate_22

Topic: fair_division   Node: 1266d16bc972

Provenance: helper lemma. OP-13, arXiv:1807.10684. IN-3215. Finite certificate for mixed_manna_rotation_loss_family after the single-module timeout. Experiments 86596, 86603.

Use the eight-item affine instance of mixed_manna_rotation_loss_family, with constant welfare and slope calculated at parameter 5. Fix the pivot good at agent 2 and the last two goods at agent 2. For agent 2 as the chore holder and all assignments of the other four items, MannaCost.block holds. Either the constant and slope are bounded by 272 and 50, or the assignment cannot dominate the proposed optimum and has an EF1 failure or admits one of the four displayed improvements.
-/

set_option synthInstance.maxHeartbeats 360000
set_option synthInstance.maxSize 3000
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

theorem mixed_manna_rotation_certificate_22 : ∀ i j y d : Fin 3, MannaCost.block ![2,2,i,j,y,d,2,2] := by
  unfold MannaCost.block MannaCost.weaker MannaCost.escapes MannaCost.improves MannaCost.bad
  decide +kernel
