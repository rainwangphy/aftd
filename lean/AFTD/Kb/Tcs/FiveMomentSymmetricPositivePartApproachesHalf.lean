import AFTD.Prelude
import AFTD.Kb.Tcs.CenteredUnitVariancePositivePartBound

/-!
# five_moment_symmetric_positive_part_approaches_half

Topic: online_algorithms   Node: 695f6f13294c

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

For every positive tolerance a symmetric four-atom law matches the first five standard normal moments and has expected positive part above one half minus that tolerance. The total weights w and 1−w are split equally between the two signs of each radius.
-/

open Finset

theorem five_moment_symmetric_positive_part_approaches_half (ε : ℝ) (hε : 0<ε) :
    ∃ a b w : ℝ, 0≤ a ∧ 0≤ b ∧ w ∈ Set.Ioo 0 1 ∧
      w*a^2+(1-w)*b^2=1 ∧ w*a^4+(1-w)*b^4=3 ∧
      1/2-ε<(w*a+(1-w)*b)/2 := by
  let s := min (1/2:ℝ) ε
  have hs : 0<s := lt_min (by norm_num) hε
  have hs₁ : s≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hsε : s≤ ε := min_le_right _ _
  let a := Real.sqrt (1-s)
  let b := Real.sqrt (1+2/s)
  let w := 2/(2+s^2)
  have A : a^2=1-s := Real.sq_sqrt (sub_nonneg.mpr hs₁)
  have B : b^2=1+2/s := Real.sq_sqrt (by positivity)
  have ha : 0≤ a := Real.sqrt_nonneg _
  have hb : 0≤ b := Real.sqrt_nonneg _
  have hden : 0<2+s^2 := by positivity
  have hw : 0<w := by dsimp only [w]; positivity
  have hw₁ : w<1 := by
    apply (div_lt_iff₀ hden).mpr
    nlinarith only [sq_pos_of_pos hs]
  have h₁ : w*a^2+(1-w)*b^2=1 := by
    rw [A,B]; dsimp only [w]; field_simp [hs.ne',hden.ne'] <;> ring
  have h₂ : w*a^4+(1-w)*b^4=3 := by
    rw [show a^4=(a^2)^2 by ring,show b^4=(b^2)^2 by ring,A,B]
    dsimp only [w]; field_simp [hs.ne',hden.ne'] <;> ring
  have wa : 1-s≤ w := by
    apply (le_div_iff₀ hden).mpr
    have hss := mul_nonneg hs.le (sub_nonneg.mpr hs₁)
    have hcube := mul_nonneg hs.le (sq_nonneg s)
    nlinarith only [hss,hcube,hs.le]
  have aa : 1-s≤ a := by
    apply (sq_le_sq₀ (sub_nonneg.mpr hs₁) ha).mp
    rw [A]
    nlinarith only [mul_nonneg hs.le (sub_nonneg.mpr hs₁)]
  refine ⟨a,b,w,ha,hb,⟨hw,hw₁⟩,h₁,h₂,?_⟩
  have lower := mul_le_mul wa aa (sub_nonneg.mpr hs₁) hw.le
  nlinarith only [lower,mul_nonneg (sub_nonneg.mpr hw₁.le) hb,hsε,sq_pos_of_pos hs]
