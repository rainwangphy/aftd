import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarNeighbors
import AFTD.Kb.Tcs.G

/-!
# op3583_planar_edge_identity

Topic: combinatorics   Node: 1cdb1852e3d2

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

The displayed linear operator on Fourier arrays is the coefficient of n(n+k+2) in the three-term comparison operator, with row i representing frequency i+1. The image of the planar test of degree n under the edge operator admits the displayed exact decomposition into a multiple of the next edge basis element minus three weighted copies.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

noncomputable def op3583_edge_map (k : ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  { toFun := fun v i => (k+2*((i:ℝ)+1))*v i - 4*((i:ℝ)+1)*v (i+1) -
        (k-2*((i:ℝ)+1))*v (i+2)
    map_add' := by intro f g; ext i; simp only [Pi.add_apply]; ring
    map_smul' := by intro a f; ext i; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }

theorem op3583_planar_edge_identity (k : ℝ) (hk : 1 ≤ k) (n : ℕ) :
    let m := (n:ℝ)+1
    let T := k+2*m-1
    let H := 2*(k-1)*(k+m)
    let A := (T-1)*(T+k)/2
    let E := op3583_edge_basis k (n+1)
    let y := fun i : ℕ => m-(i+1)
    (k*T^3) • op3583_edge_map k (op3583_planar_test k n) =
      (2*m*(k+1)*(k+2*m)*(2*m-1)*T^2) • E -
      (2*((2*k+1)*T^3-H*A)) • (fun i : ℕ => (m^2-((i:ℝ)+1)^2)*E i) -
      (2*H*(A*(T+2*m)-T^3)) • (fun i : ℕ => y i*E i) -
      (2*H*A) • (fun i : ℕ => y i^3/(k+n+(i:ℝ)+1)*E i) := by
  ext i
  have hk' : 0 < k := by linarith
  obtain ⟨h1,h2,h3,_⟩ := op3583_planar_neighbors k hk n i

  let w := k+n+(i:ℝ)+1
  let y := (n:ℝ)+1-(i+1)
  let E := op3583_edge_basis k (n+1) i
  have hw : w ≠ 0 := by unfold w; positivity
  apply mul_left_cancel₀ (mul_ne_zero hk'.ne' hw)
  simp only [op3583_edge_map,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  have hd : w * (y^3/w*E) = y^3*E := by field_simp
  unfold w y E at *
  linear_combination
    (k+2*((i:ℝ)+1))*(k+2*((n:ℝ)+1)-1)^3 * h1 -
    4*((i:ℝ)+1)*(k+2*((n:ℝ)+1)-1)^3*(k+n+i+1) * h2 -
    (k-2*((i:ℝ)+1))*(k+2*((n:ℝ)+1)-1)^3*(k+n+i+1) * h3 +
    k*2*(2*(k-1)*(k+((n:ℝ)+1)))*(((k+2*((n:ℝ)+1)-1)-1)*((k+2*((n:ℝ)+1)-1)+k)/2) * hd
