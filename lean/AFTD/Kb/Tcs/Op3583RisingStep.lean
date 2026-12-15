import AFTD.Prelude

/-!
# op3583_rising_step

Topic: combinatorics   Node: d29fa5ed4bf4

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

The normalized rising factorial of a real parameter a at j is the product of (a+i)/(i+1) for i from zero through j−1. For a positive real parameter the normalized rising factorial is positive and satisfies the two displayed relations increasing either its index or its parameter by one.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

noncomputable def op3583_rising (a : ℝ) (j : ℕ) : ℝ :=
  ∏ i ∈ range j, (a+i)/((i:ℝ)+1)

theorem op3583_rising_step (a : ℝ) (ha : 0 < a) (j : ℕ) :
    0 < op3583_rising a j ∧
    ((j:ℝ)+1)*op3583_rising a (j+1) = (a+j)*op3583_rising a j ∧
    a * op3583_rising (a+1) j = (a+j)*op3583_rising a j := by
  have hs (b : ℝ) (n : ℕ) : ((n:ℝ)+1)*op3583_rising b (n+1) =
      (b+n)*op3583_rising b n := by
    unfold op3583_rising
    rw [prod_range_succ]
    field_simp
  refine ⟨prod_pos (fun i _ => by positivity),hs a j,?_⟩
  induction j with
  | zero => simp [op3583_rising]
  | succ j ih =>
    apply mul_left_cancel₀ (by positivity : (j:ℝ)+1 ≠ 0)
    push_cast
    linear_combination a * hs (a+1) j - (a+j+1)*hs a j + (a+j+1)*ih
