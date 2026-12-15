import AFTD.Prelude
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestFourthOnly
import AFTD.Kb.Tcs.ForestSecondZero
import AFTD.Kb.Tcs.ForestLocalTest

/-!
# forest_block_obstruction

Topic: combinatorics   Node: 3f13e001ab57

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Use the same four mutually orthogonal sign vectors to decompose both shifted matrices. Only the fourth mixed difference survives, and the products of the weights have ratio −3.

If forest_local_test F G H and F(Eᵢⱼ+Eⱼᵢ)≥0 for each i≠j, then F evaluated on the one-block matrix minus the identity is −3 times F evaluated on the block matrix of 01|23 minus the identity.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_block_obstruction {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (hm : ∀ i j : Fin 4, i ≠ j →
      0 ≤ F (vecMulVec (Pi.single i 1) (Pi.single j 1) +
        vecMulVec (Pi.single j 1) (Pi.single i 1))) :
    F (forest_block_matrix (fun _ => 0) - 1) =
      -3 * F (forest_block_matrix ![0,0,1,1] - 1) := by
  let v : Fin 4 → ℝ := ![1,1,-1,-1]
  let w : Fin 4 → ℝ := ![1,-1,1,-1]
  let z : Fin 4 → ℝ := ![1,-1,-1,1]
  let u : Fin 4 → ℝ := ![1,1,1,1]
  have h2 := forest_second_zero h hm
  have h0 : forest_block_matrix (fun _ => 0) - 1 =
      (3/4:ℝ) • forest_square u + (-1/4:ℝ) • forest_square v +
      (-1/4:ℝ) • forest_square w + (-1/4:ℝ) • forest_square z := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [forest_block_matrix,Matrix.one_apply,forest_square,
      vecMulVec_apply,u,v,w,z]
  have h1 : forest_block_matrix ![0,0,1,1] - 1 =
      (1/4:ℝ) • forest_square u + (1/4:ℝ) • forest_square v +
      (-1/4:ℝ) • forest_square w + (-1/4:ℝ) • forest_square z := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [forest_block_matrix,Matrix.one_apply,forest_square,
      vecMulVec_apply,u,v,w,z]
  rw [h0,h1,forest_fourth_only h h2,forest_fourth_only h h2]
  ring
