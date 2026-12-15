import AFTD.Prelude
import AFTD.Kb.Tcs.Op3583PositiveSquare
import AFTD.Kb.Tcs.Op3583SquareInverse
import AFTD.Kb.Tcs.Op3583PlanarEdgeSign
import AFTD.Kb.Tcs.Op3583PlanarResidual
import AFTD.Kb.Tcs.Op3583RisingStep
import AFTD.Kb.Tcs.Op3583EdgeIterate

/-!
# op3583_planar_comparison

Topic: combinatorics   Node: 5500f33669e5

Provenance: helper lemma. Helper for OP-3583, arXiv:2612.17520, Conjecture 4.3 in the plane. Compare the Fourier coefficients at each angular step with autocorrelations via a triangular operator.

At parameter k equal to one or at least two any linear functional nonnegative on the square solutions through degree n is nonnegative on the degree n planar test.
-/

open Finset Filter Topology
set_option maxHeartbeats 9600000
set_option maxRecDepth 4000

theorem op3583_planar_comparison (k : ℝ) (hk : 1 ≤ k) (hk' : k = 1 ∨ 2 ≤ k)
    (n : ℕ) (φ : (ℕ → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ j ≤ n, ∀ v : ℕ → ℝ, (∀ i > j, v i = 0) →
      let g := fun l => ∑ i ∈ range (j+1), v i * v (i+l)
      op3583_square_map k j g = 0 → 0 ≤ φ g) :
    0 ≤ φ (op3583_planar_test k n) := by
  have hk0 : 0 < k := by linarith
  induction n using Nat.strong_induction_on generalizing φ with
  | h n ih =>
    obtain ⟨ψ,hψ⟩ := op3583_square_inverse k hk0 n φ
    have hb (m : ℕ) (hm : m < n) :
        0 ≤ ψ (op3583_edge_map k (op3583_planar_test k m)) := by
      apply ih m hm (ψ.comp (op3583_edge_map k))
      intro j hj v hv g hg
      have h0 (i) (hi : i ≥ n) : g i = 0 :=
        sum_eq_zero fun l _ => by rw [hv (l+i) (by omega),mul_zero]
      let C := ((n:ℝ)-j)*(k+2+n+j)
      have hpos : 0 < C := by
        have h' : (j:ℝ) < n := by exact_mod_cast show j < n by omega
        unfold C
        positivity
      have he : op3583_square_map k n g =
          op3583_square_map k j g + C • op3583_edge_map k g := by
        ext i
        simp only [op3583_edge_map,op3583_square_map,LinearMap.coe_mk,AddHom.coe_mk,
          Pi.add_apply,Pi.smul_apply,smul_eq_mul,C]
        ring
      have hh := hψ g h0
      rw [he,hg,zero_add,map_smul,smul_eq_mul] at hh
      apply nonneg_of_mul_nonneg_right _ hpos
      exact (hf j (by omega) v hv hg).trans_eq hh.symm
    have hE (j) (hj : j ≤ n) : 0 ≤ ψ (op3583_edge_basis k j) := by
      induction j using Nat.strong_induction_on with
      | h j hi =>
        cases j with
        | zero =>
          rw [show op3583_edge_basis k 0 = 0 by ext i; simp [op3583_edge_basis,op3583_slice],map_zero]
        | succ j =>
          exact op3583_planar_edge_sign k hk hk' j ψ (fun l hl => hi l hl (by omega)) (hb j hj)
    have hR : 0 ≤ ψ (op3583_square_map k n (op3583_planar_test k n)) := by
      have he := congrArg ψ (op3583_planar_residual k hk n)
      simp only [map_smul,smul_eq_mul] at he
      apply nonneg_of_mul_nonneg_right _ hk0
      rw [he]
      exact mul_nonneg (by positivity)
        (op3583_edge_iterate k hk n ψ (fun j hj => hE j hj.le)).1
    obtain ⟨v,hv,hg0,hg1,hg2⟩ := op3583_positive_square k hk0 n
    let g := fun l => ∑ i ∈ range (n+1), v i * v (i+l)
    let t := op3583_planar_test k n
    let b := t n / g n
    have ht : 0 ≤ t n := by
      simp only [t,op3583_planar_test,op3583_slice,if_pos le_rfl]
      have h1 := (op3583_rising_step (k+1) (by positivity) (n-n)).1
      have h2 := (op3583_rising_step (k+1) (by positivity) (n+n)).1
      exact mul_nonneg (by linarith) (by positivity)
    have hb' : 0 ≤ b := div_nonneg ht hg0.le
    have h0 (i) (hi : i ≥ n) : (t-b • g) i = 0 := by
      rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rcases eq_or_lt_of_le hi with he|he
      · rw [← he]
        exact sub_eq_zero.mpr (div_mul_cancel₀ _ hg0.ne').symm
      have h1 : g i = 0 := hg1 i he
      simp [h1,t,op3583_planar_test,op3583_slice,not_le.mpr he]
    have hh := hψ _ h0
    have h2 : op3583_square_map k n g = 0 := hg2
    rw [map_sub,map_smul,h2,smul_zero,sub_zero,map_sub,map_smul,smul_eq_mul] at hh
    change 0 ≤ φ t
    rw [← sub_add_cancel (φ t) (b*φ g),← hh]
    exact add_nonneg hR (mul_nonneg hb' (hf n le_rfl v hv hg2))
