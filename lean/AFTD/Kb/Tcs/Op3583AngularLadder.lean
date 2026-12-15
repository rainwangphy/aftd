import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_angular_ladder

Topic: combinatorics   Node: a57053983baa

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

An angular ladder starts with a polynomial of degree at most p with value D at one. The kth step subtracts the negative spherical Laplacian from multiplication by the eigenvalue in degree p−k. Every entry must be nonnegative on the closed unit interval from −1 to 1, and the final value at one is the product of the positive eigenvalues.
-/

open Finset Filter Topology
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

def op3583_angular_ladder (d : ℝ) (p D : ℕ) : Prop :=
  ∃ (K : ℕ → ℝ → ℝ) (c : ℕ → ℝ),
    (∀ u, K 0 u = ∑ j ∈ range (p+1), c j * (1-u)^j) ∧ K 0 1 = (D:ℝ) ∧
    (∀ k < p, ∀ z A, op3583_angular_action d z A →
      K (k+1) z = ((p:ℝ)-k)*((p:ℝ)-k+d-2)*K k z - A (K k)) ∧
    (∀ k ≤ p, ∀ z : ℝ, |z| ≤ 1 → 0 ≤ K k z) ∧
    K p 1 = ∏ k ∈ range p, ((p:ℝ)-k)*((p:ℝ)-k+d-2)
