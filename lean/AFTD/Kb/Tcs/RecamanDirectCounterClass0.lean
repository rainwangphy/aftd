import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDirectCounterU
import AFTD.Kb.Tcs.RecamanDirectCounterWalk
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_direct_counter_class0

Topic: combinatorics   Node: 972db78488c5

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; explicit counterexample to a proposed matching shortcut.

Classify all witness starts of the explicit walk when the step index is in [0,20).
-/

theorem recaman_direct_counter_class0 (i : Fin 75) (s : Fin 76)
    (hlo : 0 ≤ (i : ℕ)) (hhi : (i : ℕ) < 20)
    (hup : recaman_direct_counter_u i.succ = recaman_direct_counter_u i.castSucc + 1)
    (hw : finite_walk_witness recaman_direct_counter_u s i) :
    False := by
  have _ := hlo
  have hdec : ∀ (i : Fin 75) (s : Fin 76),
      (i : ℕ) < 20 →
      recaman_direct_counter_u i.succ = recaman_direct_counter_u i.castSucc + 1 →
      s < i.castSucc →
      recaman_direct_counter_u i.castSucc = recaman_direct_counter_u s + 1 →
      ∑ j ∈ Finset.Ico s i.castSucc, (recaman_direct_counter_u j - recaman_direct_counter_u s) ≠ -1 := by
    decide
  exact hdec i s hhi hup hw.1 hw.2.1 hw.2.2
