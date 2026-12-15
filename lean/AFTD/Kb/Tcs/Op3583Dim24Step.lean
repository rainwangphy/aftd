import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583Dim24Sequence
import AFTD.Kb.Tcs.Op3583AngularAction

/-!
# op3583_dim24_step

Topic: combinatorics   Node: 261dba8a079c

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3. Reduce the geometric assertion for arbitrary degree to a sequence of nonnegative angular polynomials by the paired radial criterion.

The degree eleven sequence in dimension 24 obeys the recurrence with angular actions and eigenvalues (11−k)(33−k) at indices k from zero through ten.
-/

open Finset Filter Topology
set_option maxHeartbeats 6400000
set_option maxRecDepth 4000

theorem op3583_dim24_step (k : ℕ) (hk : k < 11)
    (z : ℝ) (A : (ℝ → ℝ) →ₗ[ℝ] ℝ) (ha : op3583_angular_action 24 z A) :
    op3583_dim24_sequence (k+1) z =
      (11-(k:ℝ))*(11-k+24-2)*op3583_dim24_sequence k z - A (op3583_dim24_sequence k) := by
  have h₁ := ha.1
  have h₀ : A (fun u => u) = (24-1)*z := by simpa using ha.2.2 0
  have h2 : A (fun u => u^2) = _ := ha.2.2 1
  have h3 : A (fun u => u^3) = _ := ha.2.2 2
  have h4 : A (fun u => u^4) = _ := ha.2.2 3
  have h5 : A (fun u => u^5) = _ := ha.2.2 4
  have h6 : A (fun u => u^6) = _ := ha.2.2 5
  have h7 : A (fun u => u^7) = _ := ha.2.2 6
  have h8 : A (fun u => u^8) = _ := ha.2.2 7
  have h9 : A (fun u => u^9) = _ := ha.2.2 8
  have h10 : A (fun u => u^10) = _ := ha.2.2 9
  have h11 : A (fun u => u^11) = _ := ha.2.2 10
  interval_cases k <;> norm_num [op3583_dim24_sequence,map_add,map_smul,smul_eq_mul,h₀,h₁,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11] <;> ring
