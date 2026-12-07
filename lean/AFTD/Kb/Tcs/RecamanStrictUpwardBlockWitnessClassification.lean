import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_strict_upward_block_witness_classification

Topic: combinatorics   Node: 732874f3b0bb

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

For the explicit 43-step walk, every witnessed up-step and witness start is one of the nine listed pairs.
-/

def recamanUpBlockU : Fin 44 → ℤ :=
  ![0,1,2,3,2,3,2,1,0,-1,-2,-1,0,-1,-2,-3,-2,-1,-2,-3,-2,-1,-2,-1,0,1,0,-1,0,1,0,1,2,3,2,1,2,3,4,5,4,5,6,7]

theorem recamanUpBlockWalk : finite_walk 43 recamanUpBlockU := by
  intro t
  fin_cases t <;> decide

theorem recaman_strict_upward_block_witness_classification
    (i : Fin 43) (s : Fin 44)
    (hup : recamanUpBlockU i.succ = recamanUpBlockU i.castSucc + 1)
    (hw : finite_walk_witness recamanUpBlockU s i) :
    (i = 24 ∧ s = 21) ∨
    (i = 28 ∧ s = 17) ∨
    (i = 30 ∧ s = 11) ∨
    (i = 32 ∧ s = 29) ∨
    (i = 35 ∧ s = 0) ∨
    (i = 36 ∧ s = 25) ∨
    (i = 37 ∧ s = 34) ∨
    (i = 40 ∧ s = 33) ∨
    (i = 42 ∧ s = 39) := by
  have hm := recaman_witness_length_mod_four 43 recamanUpBlockU recamanUpBlockWalk s i hw
  have hh := hw.2.1
  have ha := hw.2.2
  clear hw
  fin_cases i
  all_goals try norm_num [recamanUpBlockU] at hup
  all_goals fin_cases s
  all_goals try norm_num [recamanUpBlockU] at hh
  all_goals try norm_num at hm
  all_goals norm_num [recamanUpBlockU] at ha ⊢
  all_goals first | decide | (exfalso; revert ha; decide)
