import AFTD.Prelude

/-!
# op3583_dd

Topic: combinatorics   Node: d254aeeca1bd

Provenance: helper lemma. Helper for a sufficient condition for the sign in arXiv:2612.17520, equations (5) and (6), towards OP-3583.

The divided difference of order n on consecutive nodes x_i through x_{i+n}, as a linear functional on sequences of real values. Order zero is evaluation. Division is total.
-/

open Finset Filter Topology
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

noncomputable def op3583_dd (x : ℕ → ℝ) (n : ℕ) : ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ :=
  Nat.rec (motive := fun _ => ℕ → (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (fun i => LinearMap.proj i)
    (fun k f i => (x (i+k+1) - x i)⁻¹ • (f (i+1) - f i)) n
