import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583SquareTelescope

/-!
# op3583_positive_square

Topic: combinatorics   Node: de7958814653

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

For k positive and degree m the comparison operator annihilates an autocorrelation supported through frequency m with strictly positive final coefficient.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_positive_square (k : ℝ) (hk : 0 < k) (m : ℕ) :
    ∃ v : ℕ → ℝ, (∀ i > m, v i = 0) ∧
      let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
      (0 < g m) ∧ (∀ i > m, g i = 0) ∧ op3583_square_map k m g = 0 := by
  let v := fun n => ∏ i ∈ range n,
    ((k+2+2*i)*(m-(i:ℝ)))/(((i:ℝ)+1)*(k+2+2*m-2*(i+1)))
  have hv (i) (hi : i > m) : v i = 0 := by
    exact prod_eq_zero (mem_range.mpr hi) (by simp)
  have hs (i : ℕ) : ((i:ℝ)+1)*(k+2+2*m-2*(i+1))*v (i+1) =
      (k+2+2*i)*(m-(i:ℝ))*v i := by
    by_cases h : i ≤ m
    · have h' : (i:ℝ) ≤ m := by exact_mod_cast h
      have hp : 0 < k+2+2*m-2*((i:ℝ)+1) := by linarith
      unfold v
      rw [prod_range_succ]
      have hn : 0 < k+2+2*m-((i:ℝ)+1)*2 := by linarith
      field_simp
    simp [hv i (by omega),hv (i+1) (by omega)]
  refine ⟨v,hv,?_,?_,?_⟩
  · dsimp only
    rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · rw [zero_add,show v 0 = 1 by simp [v],one_mul]
      apply prod_pos
      intro i hi
      have h' : (i:ℝ) < m := by exact_mod_cast mem_range.mp hi
      exact div_pos (mul_pos (by positivity) (by linarith)) (mul_pos (by positivity) (by linarith))
    exact fun i _ h => by rw [hv (i+m) (by omega),mul_zero]
  · intro i hi
    exact sum_eq_zero fun j _ => by rw [hv (j+i) (by omega),mul_zero]
  · exact funext fun r => op3583_square_telescope k hk m r v hv hs
