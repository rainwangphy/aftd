import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableEightDiagramMatches
import AFTD.Kb.Tcs.FlatObservableThroughSeven

/-!
# flat_observable_eight_certificate_sum

Topic: quantum   Node: 97d2197bdea9

Provenance: helper lemma. Finite check for flat_observable_through_nine on OP-4066, using experiments 70198 and 70200.

For the dimension 8 certificate, the integer coefficient of each canonical diagram vanishes after adding the scaled sum of thirteen Gram forms, the indicated trace corrections and the specified positive multiple of the empty diagram.
-/

set_option maxHeartbeats 180000000
set_option maxRecDepth 22000

theorem flat_observable_eight_certificate_sum : UpperGram.checkBin (UpperGram.toBin ((0,47913221740004334142507403750240805229842417717647482777796985237087317989951491159028368) ::
      (FlatMoment.times 9216 (FlatMoment.collect Proof8.ids Proof8.paired) ++ Proof8.moves.flatMap Proof8.path))) = true := by decide +kernel
