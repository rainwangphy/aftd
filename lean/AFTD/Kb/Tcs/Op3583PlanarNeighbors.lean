import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583RisingStep

/-!
# op3583_planar_neighbors

Topic: combinatorics   Node: 93355d8583fc

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

The edge basis element of degree m is the array of symmetric coefficients of parameter k at the strictly positive frequencies, starting with frequency one. The planar test of degree n after k steps has Fourier coefficient at l equal to n+k+1−l times the symmetric coefficient of parameter k+1. The symmetric coefficients of order m and parameter k at frequency l are the product of the two normalized rising factorials at m−l and m+l if l ≤ m and zero otherwise. Three adjacent Fourier coefficients of the planar test and the preceding edge basis element admit the displayed expressions in the next edge basis element after clearing factors.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

noncomputable def op3583_slice (k : ℝ) (n l : ℕ) : ℝ :=
  if l ≤ n then op3583_rising k (n-l)*op3583_rising k (n+l) else 0

noncomputable def op3583_planar_test (k : ℝ) (n l : ℕ) : ℝ :=
  ((n:ℝ)+k+1-l)*op3583_slice (k+1) n l

noncomputable def op3583_edge_basis (k : ℝ) (m i : ℕ) : ℝ :=
  op3583_slice k m (i+1)

theorem op3583_planar_neighbors (k : ℝ) (hk : 1 ≤ k) (m i : ℕ) :
    let t := op3583_planar_test k m
    let c := op3583_edge_basis k (m+1) i
    let r := (m:ℝ)-i
    let s := (m:ℝ)+i+2
    k^2*(k+s-1)*t i = (r+k+1)*(r+k)*s*(s-1)*c ∧
    k^2*t (i+1) = (r+k)*r*s*c ∧
    k^2*t (i+2) = r*(r-1)*(s+k)*c ∧
    (r+k-1)*(s+k-1)*op3583_edge_basis k m i = r*s*c := by
  have hk' : 0 < k := by linarith
  dsimp only [op3583_planar_test,op3583_edge_basis,op3583_slice]
  by_cases hi : i ≤ m
  · let h := m-i
    let j := m+i
    have hm : m = h+i := by omega
    have he : (m:ℝ) = h+i := by exact_mod_cast hm
    have hj : (j:ℝ) = m+i := by simp [j]
    have hsub : m+1-(i+1) = h := by omega
    have hadd : m+1+(i+1) = j+2 := by omega
    have hstep (b : ℝ) (hb : 0 < b) (n : ℕ) :
        op3583_rising b (n+1) = (b+n)*op3583_rising b n/((n:ℝ)+1) :=
      (eq_div_iff (by positivity)).mpr ((mul_comm _ _).trans (op3583_rising_step b hb n).2.1)
    have up (n : ℕ) : op3583_rising (k+1) n = (k+n)*op3583_rising k n/k :=
      (eq_div_iff hk'.ne').mpr ((mul_comm _ _).trans (op3583_rising_step k hk' n).2.2)
    simp only [if_pos hi,if_pos (show i+1 ≤ m+1 by omega),hsub,hadd]
    refine ⟨?_,?_,?_,?_⟩
    · change _ * (_ * (op3583_rising (k+1) h * op3583_rising (k+1) j)) = _
      rw [up,up,hstep k hk' (j+1),hstep k hk' j]
      push_cast
      rw [hj,he]
      field_simp
      ring
    · split
      next hle =>
        let u := m-(i+1)
        have hu : h = u+1 := by omega
        change _ * (_ * (op3583_rising (k+1) u * op3583_rising (k+1) (m+(i+1)))) = _
        rw [show m+(i+1) = j+1 by omega,hu,up,up,hstep k hk' u,hstep k hk' (j+1)]
        push_cast
        rw [hj,he,hu]
        push_cast
        field_simp
        ring
      next hle =>
        have hmi : m = i := by omega
        rw [hmi]; ring
    · split
      next hle =>
        let u := m-(i+2)
        have hu : h = u+2 := by omega
        change _ * (_ * (op3583_rising (k+1) u * op3583_rising (k+1) (m+(i+2)))) = _
        rw [show m+(i+2) = j+2 by omega,hu,up,up,hstep k hk' (u+1),hstep k hk' u]
        push_cast
        rw [hj,he,hu]
        push_cast
        field_simp
        ring
      next hle =>
        have hm : m = i ∨ m = i+1 := by omega
        rcases hm with hm|hm <;> rw [hm] <;> push_cast <;> ring
    · split
      next hle =>
        let u := m-(i+1)
        have hu : h = u+1 := by omega
        change _ * (op3583_rising k u * op3583_rising k (m+(i+1))) = _
        rw [show m+(i+1) = j+1 by omega,hu,hstep k hk' u,hstep k hk' (j+1)]
        push_cast
        rw [hj,he,hu]
        push_cast
        field_simp
        ring
      next hle =>
        have hmi : m = i := by omega
        rw [hmi]; ring
  simp [hi,show ¬i+1 ≤ m by omega,show ¬i+2 ≤ m by omega]
