import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Dd

/-!
# op3583_dd_hasDerivAt

Topic: combinatorics   Node: 153ce71dbabf

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

Any consecutive divided difference of differentiable real functions at fixed nodes has derivative the same divided difference of their derivatives at that argument.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem op3583_dd_hasDerivAt (x : ℕ → ℝ) (f : ℝ → ℕ → ℝ) (g : ℕ → ℝ)
    (p : ℕ) (t : ℝ) (hf : ∀ j ≤ p, HasDerivAt (fun u => f u j) (g j) t)
    (i n : ℕ) (h : i+n ≤ p) :
    HasDerivAt (fun u => op3583_dd x n i (f u)) (op3583_dd x n i g) t := by
  induction n generalizing i with
  | zero => exact hf i h
  | succ n ih =>
    exact ((ih (i+1) (by omega)).sub (ih i (by omega))).const_mul (x (i+n+1)-x i)⁻¹
