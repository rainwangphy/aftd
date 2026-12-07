import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanWitnessLengthModFour
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_backward_block_witness_classification

Topic: combinatorics   Node: 0fffe0d89887

Provenance: helper lemma. arXiv:2612.03291, Conjecture 7.3

For the explicitly given 37-step sign walk, the only witnessed up-steps and their witness starts are (7,4), (18,15), (28,25), (30,15), (31,4), (34,23), (35,0), and (36,33).
-/

set_option maxRecDepth 8192
set_option maxHeartbeats 0

def recamanBlockU : Fin 38 → ℤ :=
  ![0,-1,-2,-1,0,-1,0,1,2,3,4,3,2,1,0,-1,-2,-1,0,1,2,1,0,-1,-2,-3,-4,-3,-2,-1,0,1,2,1,0,1,2,3]

theorem recamanBlockWalk : finite_walk 37 recamanBlockU := by
  intro t
  fin_cases t <;> decide

theorem recaman_backward_block_witness_classification
    (i : Fin 37) (s : Fin 38)
    (hup : recamanBlockU i.succ = recamanBlockU i.castSucc + 1)
    (hw : finite_walk_witness recamanBlockU s i) :
    (i = 7 ∧ s = 4) ∨ (i = 18 ∧ s = 15) ∨
    (i = 28 ∧ s = 25) ∨ (i = 30 ∧ s = 15) ∨
    (i = 31 ∧ s = 4) ∨ (i = 34 ∧ s = 23) ∨
    (i = 35 ∧ s = 0) ∨ (i = 36 ∧ s = 33) := by
  have hm := recaman_witness_length_mod_four 37 recamanBlockU recamanBlockWalk s i hw
  have hh := hw.2.1
  have ha := hw.2.2
  clear hw
  fin_cases i
  all_goals try norm_num [recamanBlockU] at hup
  all_goals fin_cases s
  all_goals try norm_num [recamanBlockU] at hh
  all_goals try norm_num at hm
  all_goals norm_num [recamanBlockU] at ha ⊢
  all_goals first | decide | (exfalso; revert ha; decide)
