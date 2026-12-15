import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarEdgeIdentity
import AFTD.Kb.Tcs.Op3583EdgeIterate
import AFTD.Kb.Tcs.Op3583EdgeMultipliers

/-!
# op3583_planar_edge_sign

Topic: combinatorics   Node: b5139293f1cb

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

For k equal to one or at least two, a linear functional nonnegative on all earlier edge elements and on the edge operator applied to the degree n planar test is nonnegative on edge element n+1.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_planar_edge_sign (k : ℝ) (hk : 1 ≤ k) (hk' : k = 1 ∨ 2 ≤ k) (n : ℕ)
    (ψ : (ℕ → ℝ) →ₗ[ℝ] ℝ) (hp : ∀ j < n+1, 0 ≤ ψ (op3583_edge_basis k j))
    (hb : 0 ≤ ψ (op3583_edge_map k (op3583_planar_test k n))) :
    0 ≤ ψ (op3583_edge_basis k (n+1)) := by
  let m := (n:ℝ)+1
  let T := k+2*m-1
  let H := 2*(k-1)*(k+m)
  let A := (T-1)*(T+k)/2
  have hm : 1 ≤ m := by unfold m; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk0 : 0 < k := by linarith
  have hm0 : 0 < m := by linarith
  have hT : 2 ≤ T := by unfold T; linarith
  have hh : 0 ≤ H := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by positivity)
  have hT0 : 0 < T := by linarith
  have hA : 0 ≤ A := div_nonneg (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have hx : 0 ≤ (2*k+1)*T^3-H*A := by
    have hx1 : H*A ≤ (2*k)*T*(T*T) := by
      have hx2 : H ≤ (2*k)*T := by
        unfold H
        unfold T; gcongr <;> linarith
      have hx3 : A ≤ T*T := by
        unfold A
        rw [div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_assoc]
        unfold T; gcongr <;> linarith
      exact mul_le_mul hx2 hx3 hA (by positivity)
    nlinarith [show 0 ≤ T^3 by positivity]
  have hy := (op3583_edge_multipliers k hk (n+1) ψ hp).2.1
  have hd := (op3583_edge_multipliers k hk (n+1) ψ hp).1
  have hz := (op3583_edge_iterate k hk (n+1) ψ hp).2 (k+n) (by positivity)
  push_cast at hy hd hz
  have hyy : 0 ≤ 2*H*(A*(T+2*m)-T^3) *
      ψ (fun i : ℕ => (m-(i+1))*op3583_edge_basis k (n+1) i) := by
    by_cases hn : n = 0
    · have he : (fun i : ℕ => (m-(i+1))*op3583_edge_basis k (n+1) i) = 0 := by
        ext i
        cases i <;> simp [m,hn,op3583_edge_basis,op3583_slice]
      rw [he,map_zero,mul_zero]
    rcases hk' with hh1|hh1
    · simp [H,hh1]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hn2 : 0 ≤ m-2 := by unfold m; linarith
    have hk2 : 0 ≤ k-2 := by linarith
    have ha : 0 ≤ A*(T+2*m)-T^3 := by
      unfold A T
      generalize h : k-2 = x at *
      generalize h' : m-2 = z at *
      rw [show k = x+2 by linarith,show m = z+2 by linarith]
      ring_nf
      positivity
    exact mul_nonneg (by positivity) hy
  have hp1 := mul_nonneg (show 0 ≤ 2*((2*k+1)*T^3-H*A) by positivity) hd
  have hp2 := mul_nonneg (show 0 ≤ 2*H*A by positivity) hz
  have eq := congrArg ψ (op3583_planar_edge_identity k hk n)
  simp only [map_sub,map_smul,smul_eq_mul] at eq
  have h2m : 0 < 2*m-1 := by linarith
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2*m*(k+1)*(k+2*m)*(2*m-1)*T^2)
  have hb' := mul_nonneg (by positivity : 0 ≤ k*T^3) hb
  unfold H A T m at *
  linarith only [hb',eq,hp1,hp2,hyy]
