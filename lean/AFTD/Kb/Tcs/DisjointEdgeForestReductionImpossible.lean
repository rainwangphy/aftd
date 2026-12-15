import AFTD.Prelude
import AFTD.Kb.Tcs.ForestReductionLocal
import AFTD.Kb.Tcs.ForestBlockObstruction
import AFTD.Kb.Tcs.ForestRealStable
import AFTD.Kb.Tcs.ForestBlockMatrix
import AFTD.Kb.Tcs.ForestDisjointReduction
import AFTD.Kb.Tcs.ForestEdgePolynomial
import AFTD.Kb.Tcs.ForestGramPolynomial
import AFTD.Kb.Tcs.ForestLocalTest

/-!
# disjoint_edge_forest_reduction_impossible

Topic: combinatorics   Node: 06a094fb724f

Provenance: original. Related work: arXiv:2612.21051, Section 8, open existence question for disjoint edges, negated. The paper rules out diagonal pencils and gives approximate solutions. Here W encodes arbitrary rank-one Hermitian positive semidefinite coefficients as outer products of its nonzero complex rows. The block determinant identity is forest_block_determinant. This concerns the exact conditions of Lemma 6.1. Negative correlation itself remains a separate question.

There is no positive natural number m for which there exist a complex m by 4 matrix W and a real-linear map Ψ from real polynomials in m variables to real polynomials in two variables satisfying forest_disjoint_reduction W Ψ.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_edge_evaluation (a b c d : ℝ) :
    (forest_diagonal_line (forest_edge_polynomial a b c d)).eval 0 = a - b - c + d := by
  simp [forest_diagonal_line,forest_edge_polynomial]
  ring

theorem forest_single_merge (i j : Fin 4) (hij : i ≠ j) :
    ∃ π : Fin 4 → Fin 4, forest_block_matrix π - 1 =
      vecMulVec (Pi.single i 1) (Pi.single j 1) + vecMulVec (Pi.single j 1) (Pi.single i 1) ∧
      ¬ ((π 0 = π 2 ∧ π 1 = π 3) ∨ (π 0 = π 3 ∧ π 1 = π 2)) := by
  refine ⟨fun x => if x = j then i else x,?_,?_⟩
  · ext k l
    simp only [forest_block_matrix,Matrix.sub_apply,Matrix.of_apply,Matrix.one_apply,
      Matrix.add_apply,vecMulVec_apply,Pi.single_apply]
    split_ifs <;> first | ring1 | grind
  fin_cases i <;> fin_cases j <;> decide

theorem disjoint_edge_forest_reduction_impossible :
    ¬ ∃ m : ℕ, 0 < m ∧ ∃ (W : Matrix (Fin m) (Fin 4) ℂ)
      (Ψ : MvPolynomial (Fin m) ℝ →ₗ[ℝ] MvPolynomial (Fin 2) ℝ),
      forest_disjoint_reduction W Ψ := by
  rintro ⟨m,_,W,Ψ,h⟩
  let F := fun X => (forest_diagonal_line (Ψ (forest_gram_polynomial W (1+X)))).eval 0
  obtain ⟨G,H,ht⟩ := forest_reduction_local h
  have hm (i j : Fin 4) (hij : i ≠ j) :
      0 ≤ F (vecMulVec (Pi.single i 1) (Pi.single j 1) +
        vecMulVec (Pi.single j 1) (Pi.single i 1)) := by
    obtain ⟨π,he,hp⟩ := forest_single_merge i j hij
    obtain ⟨a,b,c,d,eq,ha,_,_,hd,ha',hb,hc⟩ := h.2.1 π
    unfold F
    rw [← he,show (1 : Matrix (Fin 4) (Fin 4) ℝ) + (forest_block_matrix π - 1) = forest_block_matrix π by abel,eq,forest_edge_evaluation]
    by_cases e : π 0 = π 1 <;> by_cases f : π 2 = π 3 <;>
      simp [e,f,hp] at ha' hb hc <;> linarith
  have hl (π : Fin 4 → Fin 4) (e : π 0 = π 1) (f : π 2 = π 3) :
      1 ≤ F (forest_block_matrix π - 1) := by
    obtain ⟨a,b,c,d,eq,ha,_,_,hd,_,hb,hc⟩ := h.2.1 π
    unfold F
    rw [show (1 : Matrix (Fin 4) (Fin 4) ℝ) + (forest_block_matrix π - 1) = forest_block_matrix π by abel,eq,forest_edge_evaluation]
    simp [e,f] at hb hc
    linarith
  have hh : F (forest_block_matrix (fun _ => 0) - 1) =
      -3 * F (forest_block_matrix ![0,0,1,1] - 1) := forest_block_obstruction ht hm
  linarith [hl (fun _ => 0) rfl rfl,hl ![0,0,1,1] rfl rfl]
