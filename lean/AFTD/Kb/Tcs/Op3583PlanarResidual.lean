import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarNeighbors
import AFTD.Kb.Tcs.G

/-!
# op3583_planar_residual

Topic: combinatorics   Node: 4b7a7c906c3b

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

The displayed three-term operator on real arrays is indexed by parameter k and degree n. It annihilates the Fourier coefficients of the square of a suitable trigonometric polynomial. The comparison operator at degree m sends the mth planar test to a positive multiple of the mth edge element weighted by y(y+k)(y+k+1) with y=m−l.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

noncomputable def op3583_square_map (k : ℝ) (n : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  { toFun := fun v i =>
      (k+2*((i:ℝ)+1))*(n-(i:ℝ))*(k+2+i+n)*v i -
      2*((i:ℝ)+1)*((k+2)^2+2*(k+2)*n-(k+2)-2*((i:ℝ)+1)^2+2*(n:ℝ)^2)*v (i+1) -
      (k-2*((i:ℝ)+1))*((i:ℝ)+2+n)*(k-i+n)*v (i+2)
    map_add' := by intro f g; ext i; simp only [Pi.add_apply]; ring
    map_smul' := by intro a f; ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

theorem op3583_planar_residual (k : ℝ) (hk : 1 ≤ k) (m : ℕ) :
    let y := fun i : ℕ => (m:ℝ)-(i+1)
    k • op3583_square_map k m (op3583_planar_test k m) =
      (2*(k+m+1)) • (fun i => y i*(y i+k)*(y i+k+1)*op3583_edge_basis k m i) := by
  ext i
  have hk' : 0 < k := by linarith
  have h := op3583_planar_neighbors k hk m i
  obtain ⟨h1,h2,h3,h4⟩ := h
  let t := k+(m:ℝ)+i+1
  apply mul_left_cancel₀ (by unfold t; positivity : k*t ≠ 0)
  simp only [op3583_square_map,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,t]
  linear_combination
    (k+2*((i:ℝ)+1))*(m-(i:ℝ))*(k+2+i+m) * h1 -
    2*((i:ℝ)+1)*((k+2)^2+2*(k+2)*m-(k+2)-2*((i:ℝ)+1)^2+2*(m:ℝ)^2)*(k+m+i+1) * h2 -
    (k-2*((i:ℝ)+1))*((i:ℝ)+2+m)*(k-i+m)*(k+m+i+1) * h3 -
    2*k*(k+m+1)*((m:ℝ)-(i+1))*((m:ℝ)-(i+1)+k+1) * h4
