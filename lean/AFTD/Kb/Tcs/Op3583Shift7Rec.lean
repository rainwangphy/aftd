import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Shift7
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_shift7_rec

Topic: combinatorics   Node: 8463ecb5b2e5

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

Each of the 7 successive angular polynomials is obtained by multiplying by the current eigenvalue and subtracting the angular action.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_shift7_rec (d : ℝ) (hd : 2 ≤ d) (k : ℕ) (hk : k < 7)
    (z : ℝ) (A : (ℝ → ℝ) →ₗ[ℝ] ℝ) (ha : op3583_angular_action d z A) :
    op3583_shift7 d (k+1) z = (7-(k:ℝ))*(7-k+d-2)*op3583_shift7 d k z - A (op3583_shift7 d k) := by
  have hp : 0 < d := by linarith
  have h₁ := ha.1
  have h₀ : A (fun u => u) = (d-1)*z := by simpa using ha.2.2 0
  have h2 : A (fun u => u^2) = _ := ha.2.2 1
  have h3 : A (fun u => u^3) = _ := ha.2.2 2
  have h4 : A (fun u => u^4) = _ := ha.2.2 3
  have h5 : A (fun u => u^5) = _ := ha.2.2 4
  have h6 : A (fun u => u^6) = _ := ha.2.2 5
  have h7 : A (fun u => u^7) = _ := ha.2.2 6
  interval_cases k <;> norm_num [op3583_shift7,map_add,map_smul,smul_eq_mul,h₀,h₁,h2,h3,h4,h5,h6,h7] <;> field_simp <;> ring
