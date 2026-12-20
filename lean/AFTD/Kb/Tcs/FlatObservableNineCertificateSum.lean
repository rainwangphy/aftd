import AFTD.Prelude
import AFTD.Kb.Tcs.FlatObservableNineDiagramMatches
import AFTD.Kb.Tcs.FlatObservableThroughSeven
import AFTD.Kb.Tcs.FlatObservableEightDiagramMatches

/-!
# flat_observable_nine_certificate_sum

Topic: quantum   Node: 7b3a6db5da00

Provenance: helper lemma. Finite check for flat_observable_through_nine on OP-4066, using experiments 70198 and 70201.

For the dimension 9 certificate, the integer coefficient of each canonical diagram vanishes after adding the scaled sum of thirteen Gram forms, the indicated trace corrections and the specified positive multiple of the empty diagram.
-/

set_option maxHeartbeats 180000000
set_option maxRecDepth 22000

theorem flat_observable_nine_certificate_sum : UpperGram.checkBin (UpperGram.toBin ((0,21862088734896108029469480324635107735798164933092186489338298613847772195377124980887213578910) ::
      (FlatMoment.times 450018990 (FlatMoment.collect Proof9.ids Proof9.paired) ++ Proof9.moves.flatMap Proof9.path))) = true := by decide +kernel
