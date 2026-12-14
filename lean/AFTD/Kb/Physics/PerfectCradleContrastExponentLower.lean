import AFTD.Prelude
import AFTD.Kb.Physics.PerfectCradleTwoModeContrastBound
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainContrast

/-!
# perfect_cradle_contrast_exponent_lower

Topic: classical_mechanics   Node: 982dd3183ef3

Provenance: original. Related work: AFTD argument for OP-3551, a question posed here on arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. The paper gives the odd-gap inverse construction. OP-3551 asks for contrast control in terms of the largest allowed gap D, uniformly in length. Full lower direction of perfect_cradle_uniform_contrast_exponent_one. The upper construction remains open.

For every real α>1 and every real C′>0, there are natural numbers n≥1 and odd D≥3 such that every m : Fin (n+1) → ℝ and k : Fin n → ℝ satisfying is_odd_gap_symmetric_spring_chain n D m k obeys 1+C′/D^α < spring_chain_contrast m k, where the power is real.
-/

theorem perfect_cradle_contrast_exponent_lower (α : ℝ) (hα : 1 < α) (C' : ℝ) (_hC : 0 < C') :
    ∃ n D : ℕ, 1 ≤ n ∧ Odd D ∧ 3 ≤ D ∧
      ∀ (m : Fin (n+1) → ℝ) (k : Fin n → ℝ), is_odd_gap_symmetric_spring_chain n D m k →
        1 + C' / (D : ℝ)^α < spring_chain_contrast m k := by
  have ht := (tendsto_rpow_atTop (sub_pos.2 hα)).eventually_gt_atTop (8 * C')
  obtain ⟨x0,hx0⟩ := Filter.eventually_atTop.1 ht
  let D := 2 * ⌈|x0|⌉₊ + 3
  have low : 3 ≤ D := by unfold D; omega
  have pd : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have big : x0 ≤ (D:ℝ) := by
    unfold D
    push_cast
    linarith [Nat.le_ceil |x0|,le_abs_self x0, Nat.cast_nonneg (α := ℝ) ⌈|x0|⌉₊]
  have hg := hx0 D big
  have ec : C' / (D:ℝ)^α < 1 / (8 * D) := by
    have e : (D:ℝ)^α = (D:ℝ)^(α-1) * D := by
      rw [← Real.rpow_add_one pd.ne', sub_add_cancel]
    rw [e, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hg pd]
  let x := Real.pi / 2 * Real.sqrt D
  have ex : 4 * x^2 = Real.pi^2 * D := by
    unfold x
    rw [mul_pow,Real.sq_sqrt pd.le]
    ring
  have px : 2 < x := by
    have hs : (3:ℝ)/2 < Real.sqrt D := by
      apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt pd.le]
      linarith [show (3:ℝ) ≤ D by exact_mod_cast low]
    unfold x
    nlinarith [Real.pi_gt_three]
  let n := ⌈x⌉₊ - 1
  have hn : 2 ≤ n := by
    have : (2:ℕ) < ⌈x⌉₊ := by exact_mod_cast (px.trans_le (Nat.le_ceil x))
    unfold n
    omega
  have ce : (n:ℝ)+1 = (⌈x⌉₊:ℝ) := by
    exact_mod_cast (show n+1 = ⌈x⌉₊ by unfold n at *; omega)
  have c1 : x ≤ (n:ℝ)+1 := ce.symm ▸ Nat.le_ceil x
  have c2 : (n:ℝ)+1 ≤ 2*x := by
    rw [ce]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ x by linarith)]
  have hd : Real.pi^2 * D ≤ 4 * ((n:ℝ)+1)^2 := by
    rw [← ex]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) c1 2) (by norm_num)
  have cf : 1 / (8 * (D:ℝ)) ≤ Real.pi^2 / (8 * ((n:ℝ)+1)^2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [ex, pow_le_pow_left₀ (by positivity) c2 2]
  refine ⟨n,D,by omega,⟨⌈|x0|⌉₊ + 1, by unfold D; ring⟩,low,fun m k h => ?_⟩
  exact lt_of_lt_of_le (add_lt_add_right (ec.trans_le cf) 1)
    (perfect_cradle_two_mode_contrast_bound hn hd m k h)
