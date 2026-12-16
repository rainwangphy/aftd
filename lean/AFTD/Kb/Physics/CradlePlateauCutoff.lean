import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonantCarrierSelection

/-!
# cradle_plateau_cutoff

Topic: classical_mechanics   Node: 11c485f7f65a

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Clamp the minimum of (M/X)y−2 and (M/X)(MX/2−y) to [0,1]. The minimum and the clamp preserve the common Lipschitz constant.

For real M≥16 and X>0, a function bounded by one in absolute value with Lipschitz constant M/X can be supported on [2X/M,MX/2] while identically one on [4X/M,MX/4].
-/

theorem cradle_plateau_cutoff {M X : ℝ} (pm : 16 ≤ M) (px : 0 < X) :
    ∃ χ : ℝ → ℝ,
      (∀ y, χ y ≠ 0 → 2*(X/M) ≤ y ∧ y ≤ (M*X)/2) ∧
      (∀ y, |χ y| ≤ 1) ∧ (∀ y z, |χ y-χ z| ≤ M*|y-z|/X) ∧
      (∀ y, 4*(X/M) ≤ y → y ≤ (M*X)/4 → χ y = 1) := by
  let C : ℝ := M / X
  have hMpos : 0 < M := by linarith
  have hC : 0 < C := by dsimp [C]; positivity
  have hCXM : C * (X/M) = 1 := by dsimp [C]; field_simp
  have hXMpos : 0 < X/M := by positivity
  refine ⟨fun y => max 0 (min 1 (min (C*y - 2) (C*(M*X/2 - y)))), ?_, ?_, ?_, ?_⟩
  · intro y hy
    have hmax : max (0:ℝ) (min 1 (min (C*y - 2) (C*(M*X/2 - y)))) ≠ 0 := hy
    have hpos : 0 < min 1 (min (C*y - 2) (C*(M*X/2 - y))) := by
      by_contra hle
      push Not at hle
      apply hmax
      rw [max_eq_left hle]
    have hmin : 0 < min (C*y - 2) (C*(M*X/2 - y)) := lt_of_lt_of_le hpos (min_le_right _ _)
    constructor
    · have h1 : 0 < C*y - 2 := lt_of_lt_of_le hmin (min_le_left _ _)
      have hcy : 2 < C*y := by linarith
      have hmul : 2*(X/M) < (C*y)*(X/M) := mul_lt_mul_of_pos_right hcy hXMpos
      have heq : (C*y)*(X/M) = y := by
        calc (C*y)*(X/M) = (C*(X/M))*y := by ring
          _ = y := by rw [hCXM, one_mul]
      exact (heq ▸ hmul).le
    · have h2 : 0 < C*(M*X/2 - y) := lt_of_lt_of_le hmin (min_le_right _ _)
      have hsub : 0 < M*X/2 - y := (mul_pos_iff_of_pos_left hC).mp h2
      linarith
  · intro y
    have h0 : 0 ≤ max (0:ℝ) (min 1 (min (C*y - 2) (C*(M*X/2 - y)))) := le_max_left _ _
    have h1 : max (0:ℝ) (min 1 (min (C*y - 2) (C*(M*X/2 - y)))) ≤ 1 := by
      apply max_le
      · norm_num
      · exact le_trans (min_le_left _ _) (by norm_num)
    exact abs_le.mpr ⟨by linarith, h1⟩
  · intro y z
    have hC0 : 0 ≤ C := le_of_lt hC
    have hf : |C*y - 2 - (C*z - 2)| ≤ C * |y-z| := by
      have : C*y - 2 - (C*z - 2) = C*(y-z) := by ring
      rw [this, abs_mul, abs_of_nonneg hC0]
    have hg : |C*(M*X/2 - y) - C*(M*X/2 - z)| ≤ C * |y-z| := by
      have : C*(M*X/2 - y) - C*(M*X/2 - z) = C*(z-y) := by ring
      rw [this, abs_mul, abs_of_nonneg hC0, abs_sub_comm]
    have hm := abs_min_sub_min_le_max (C*y - 2) (C*(M*X/2 - y)) (C*z - 2) (C*(M*X/2 - z))
    have hm' : |min (C*y - 2) (C*(M*X/2 - y)) - min (C*z - 2) (C*(M*X/2 - z))| ≤ C * |y-z| := by
      refine hm.trans ?_
      rw [max_le_iff]
      exact ⟨hf, hg⟩
    have hm1 := abs_min_sub_min_le_max (1:ℝ) (min (C*y - 2) (C*(M*X/2 - y))) 1 (min (C*z - 2) (C*(M*X/2 - z)))
    have hm1' : |min 1 (min (C*y - 2) (C*(M*X/2 - y))) - min 1 (min (C*z - 2) (C*(M*X/2 - z)))| ≤ C * |y-z| := by
      refine hm1.trans ?_
      rw [max_le_iff]
      constructor
      · simp only [sub_self, abs_zero]
        positivity
      · exact hm'
    have hmax := abs_max_sub_max_le_max (0:ℝ) (min 1 (min (C*y - 2) (C*(M*X/2 - y)))) 0 (min 1 (min (C*z - 2) (C*(M*X/2 - z))))
    have hmax' : |max 0 (min 1 (min (C*y - 2) (C*(M*X/2 - y)))) - max 0 (min 1 (min (C*z - 2) (C*(M*X/2 - z))))| ≤ C * |y-z| := by
      refine hmax.trans ?_
      rw [max_le_iff]
      constructor
      · simp only [sub_self, abs_zero]
        positivity
      · exact hm1'
    simpa [C, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hmax'
  · intro y hyl hyr
    have h1 : 1 ≤ C*y - 2 := by
      have h4 : 4 ≤ C*y := by
        calc (4:ℝ) = C*(4*(X/M)) := by
              calc (4:ℝ) = 4*(C*(X/M)) := by rw [hCXM]; norm_num
                _ = C*(4*(X/M)) := by ring
          _ ≤ C*y := mul_le_mul_of_nonneg_left hyl (le_of_lt hC)
      linarith
    have h2 : 1 ≤ C*(M*X/2 - y) := by
      have hsub : M*X/4 ≤ M*X/2 - y := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsub (le_of_lt hC)
      have hval : C*(M*X/4) = M^2/4 := by
        dsimp [C]
        field_simp
      rw [hval] at hmul
      have hM2 : (1:ℝ) ≤ M^2/4 := by nlinarith
      exact hM2.trans hmul
    have hmin : 1 ≤ min (C*y - 2) (C*(M*X/2 - y)) := le_min h1 h2
    have hmin1 : min 1 (min (C*y - 2) (C*(M*X/2 - y))) = 1 := min_eq_left hmin
    simp [hmin1]
