import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PlanarResidual

/-!
# op3583_square_telescope

Topic: combinatorics   Node: 27c3919de9e9

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

If v vanishes above m and satisfies the displayed first-order relation, the autocorrelation of v is killed in every row by the degree m comparison operator for k positive.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_square_telescope (k : ℝ) (hk : 0 < k) (m r : ℕ)
    (v : ℕ → ℝ) (hv : ∀ i > m, v i = 0)
    (hs : ∀ i : ℕ, ((i:ℝ)+1)*(k+2+2*m-2*(i+1))*v (i+1) =
      (k+2+2*i)*(m-(i:ℝ))*v i) :
    let g := fun l => ∑ i ∈ range (m+1), v i * v (i+l)
    op3583_square_map k m g r = 0 := by
  let l := (r:ℝ)+1
  let n := (m:ℝ)
  let a := k+2
  let P := fun x : ℝ => x*(a+2*n-2*x)
  let Q := fun x : ℝ => (a+2*x)*(n-x)
  let R := fun x : ℝ => (2*a-4)*l*x+a^2*n+a^2+2*a*l^2-a*l*n-a*l+a*n^2-2*a*n-
    3*a-4*l^2+2*l*n+2*l-2*n^2+2
  let U := (a+2*l-2)*(n-(l-1))*(a+l-1+n)
  let V := -2*l*(a^2+2*a*n-a-2*l^2+2*n^2)
  let W := -(a-2*l-2)*(l+1+n)*(a-l-1+n)
  let Z := fun x : ℝ => -l*(a^2-2*a*x-a*l+3*a*n-a+4*x-2*l^2+2*l+2*n^2-2*n)
  let H := fun i : ℕ => P i * R i * v i * v (i+r) / P ((i:ℝ)+l)
  have hp (i : ℕ) (h : i+r ≤ m) : P ((i:ℝ)+l) ≠ 0 := by
    have h' : (i:ℝ)+r ≤ m := by exact_mod_cast h
    dsimp only [P,a,n,l]
    exact (mul_pos (by positivity) (by linarith)).ne'
  have hstep (i : ℕ) : H i = U*(v i*v (i+r)) + Z i*(v i*v (i+r+1)) := by
    by_cases h : i+r ≤ m
    · have hh : P ((i:ℝ)+l)*v (i+r+1) = Q ((i:ℝ)+l-1)*v (i+r) := by
        have h1 := hs (i+r)
        push_cast at h1
        dsimp only [P,Q,a,l,n]
        linear_combination h1
      unfold H
      rw [div_eq_iff (hp i h)]
      dsimp only [P,Q,R,U,Z] at hh ⊢
      linear_combination -Z i * v i * hh
    · rw [show H i = 0 by simp [H,hv _ (show i+r > m by omega)],
        hv _ (show i+r > m by omega),hv _ (show i+r+1 > m by omega)]
      ring
  have hstep' (i : ℕ) : H (i+1) =
      (Z i - V)*(v i*v (i+r+1)) - W*(v i*v (i+r+2)) := by
    by_cases h : i+1+r ≤ m
    · have h1 : P ((i:ℝ)+1)*v (i+1) = Q i * v i := hs i
      have h2 : P ((i:ℝ)+1+l)*v (i+r+2) = Q ((i:ℝ)+l)*v (i+r+1) := by
        have h2 := hs (i+r+1)
        push_cast at h2
        dsimp only [P,Q,a,l,n]
        linear_combination h2
      unfold H
      rw [div_eq_iff (hp _ h),show i+1+r = i+r+1 by omega]
      push_cast
      dsimp only [P,Q,R,Z,V,W] at h1 h2 ⊢
      linear_combination R ((i:ℝ)+1) * v (i+r+1) * h1 + W * v i * h2
    · have h' : i+r+1 > m := by omega
      simp [H,show i+1+r = i+r+1 by omega,hv _ h',hv _ (show i+r+2 > m by omega)]
  have hh : ∑ i ∈ range (m+1), (U*(v i*v (i+r))+V*(v i*v (i+r+1))+W*(v i*v (i+r+2))) = 0 := by
    trans ∑ i ∈ range (m+1), (H i-H (i+1))
    · exact sum_congr rfl fun i _ => by rw [hstep i,hstep' i]; ring
    rw [sum_range_sub']
    simp [H,P,hv _ (show m+1 > m by omega)]
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh
  dsimp only [op3583_square_map,LinearMap.coe_mk,AddHom.coe_mk]
  simp only [← Nat.add_assoc]
  dsimp only [U,V,W,l,n,a] at hh
  linear_combination hh
