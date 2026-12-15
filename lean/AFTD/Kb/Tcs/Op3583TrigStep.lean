import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarNeighbors
import AFTD.Kb.Tcs.Op3583RisingStep

/-!
# op3583_trig_step

Topic: combinatorics   Node: 60ca31548b08

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

Multiplying the planar test coefficient by (n+1)²−l² lowers the degree by one and increases k by one with the factor (k+1)².
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_trig_step (k n l : ℕ) :
    (((n:ℝ)+1)^2-(l:ℝ)^2)*op3583_planar_test k (n+1) l =
      ((k:ℝ)+1)^2*op3583_planar_test (k+1:ℝ) n l := by
  have h (j : ℕ) : ((j:ℝ)+1)*op3583_rising ((k:ℝ)+1) (j+1) =
      ((k:ℝ)+1)*op3583_rising ((k:ℝ)+1+1) j :=
    (op3583_rising_step _ (by positivity : 0 < (k:ℝ)+1) j).2.1.trans
      (op3583_rising_step _ (by positivity : 0 < (k:ℝ)+1) j).2.2.symm
  by_cases hl : l ≤ n
  · simp only [op3583_planar_test,op3583_slice,if_pos hl,if_pos (show l ≤ n+1 by omega)]
    rw [show n+1-l = n-l+1 by omega,show n+1+l = n+l+1 by omega]
    have he := congrArg₂ (fun a b : ℝ => a*b) (h (n-l)) (h (n+l))
    rw [Nat.cast_sub hl,Nat.cast_add] at he
    push_cast
    linear_combination ((n:ℝ)+k+2-l) * he
  by_cases h' : l = n+1
  · subst l
    simp [op3583_planar_test,op3583_slice]
  simp [op3583_planar_test,op3583_slice,hl,show ¬l ≤ n+1 by omega]
