import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanDirectCounterU
import AFTD.Kb.Tcs.RecamanDirectCounterWalk
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# recaman_direct_counter_class60

Topic: combinatorics   Node: a00bb2892d76

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; explicit counterexample to a proposed matching shortcut.

Classify all witness starts of the explicit walk when the step index is in [60,75).
-/

theorem recaman_direct_counter_class60 (i : Fin 75) (s : Fin 76)
    (hlo : 60 ≤ (i : ℕ)) (hhi : (i : ℕ) < 75)
    (hup : recaman_direct_counter_u i.succ = recaman_direct_counter_u i.castSucc + 1)
    (hw : finite_walk_witness recaman_direct_counter_u s i) :
    (i = 60 ∧ s = 49) ∨ (i = 62 ∧ s = 15) ∨ (i = 63 ∧ s = 0) ∨ (i = 64 ∧ s = 61) ∨ (i = 67 ∧ s = 44) ∨ (i = 68 ∧ s = 57) ∨ (i = 69 ∧ s = 66) ∨ (i = 72 ∧ s = 65) ∨ (i = 74 ∧ s = 71) := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 0 in
      have hm := recaman_witness_length_mod_four 75 recaman_direct_counter_u recaman_direct_counter_walk s i hw
      have hh := hw.2.1
      have ha := hw.2.2
      have hs := hw.1
      clear hw
      fin_cases i
      all_goals try norm_num at hlo
      all_goals try norm_num at hhi
      all_goals try norm_num [recaman_direct_counter_u] at hup
      all_goals fin_cases s
      all_goals try norm_num at hs
      all_goals try norm_num at hm
      all_goals try norm_num [recaman_direct_counter_u] at hh
      all_goals try norm_num [recaman_direct_counter_u] at ha
      all_goals try norm_num [recaman_direct_counter_u]
      all_goals first | decide | (exfalso; revert ha; decide)
