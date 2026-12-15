import AFTD.Prelude

/-!
# op3583_angular_action

Topic: combinatorics   Node: f7efbb4cd493

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

An angular action at z is a real linear functional agreeing with the negative spherical Laplacian on constant functions and on all positive powers of u and of 1−u, evaluated at z. The formula is (d−1)z times the first derivative minus (1−z²) times the second derivative.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

def op3583_angular_action (d z : ℝ) (A : (ℝ → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  A (fun _ => 1) = 0 ∧
    (∀ n : ℕ, A (fun u => (1-u)^(n+1)) =
      ((n:ℝ)+1)*((n+d-1)*(1-z)^(n+1) - (2*n+d-1)*(1-z)^n)) ∧
    (∀ n : ℕ, A (fun u => u^(n+1)) =
      ((n:ℝ)+1)*((n+d-1)*z^(n+1) - n*z^(n-1)))
