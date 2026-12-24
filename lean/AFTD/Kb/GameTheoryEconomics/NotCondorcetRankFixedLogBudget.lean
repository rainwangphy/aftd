import AFTD.Prelude
import AFTD.Tactic.NumBounds

/-!
# not_condorcet_rank_fixed_log_budget

Topic: social_choice   Node: a2d90c9d0f81

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate approach to condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/shared_erasure.md. Background on opposition in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

There are no real g,h,z,e,f satisfying all of .11≤g≤.61⁴, .25≤h≤.75⁴, 0≤z≤h−.25, 0<e≤(z/(h−g))⁴, 0<f≤((.75−h)/(1−h))⁴, log h≤4 RankLogCost.fee (1−h) (.75−h) f and log g≤4(RankLogCost.fee (h−g) z e + RankLogCost.fee (1−h) (.61−g−z) e). The fee at (m,z,e) is m log(e+(1−e)z/m)/(1−e).
-/

namespace RankLogCost

noncomputable def fee (m z e : ℝ) : ℝ := m * (Real.log (e+(1-e)*(z/m))/(1-e))

lemma support {m z e r b : ℝ} (hm : 0 < m) (hz : 0 ≤ z) (he : 0 < e)
    (he' : e < 1) (hr : 0 < r) (h : r*e-1-Real.log r ≤ b*(1-e)) :
    fee m z e ≤ r*z+b*m := by
  have E := sub_pos.mpr he'
  have D : 0 < e+(1-e)*(z/m) := by positivity
  have J := Real.log_le_sub_one_of_pos (mul_pos hr D)
  rw [Real.log_mul hr.ne' D.ne'] at J
  have A : Real.log (e+(1-e)*(z/m))/(1-e) ≤ r*(z/m)+b := by
    apply (div_le_iff₀ E).mpr
    linarith only [h,J]
  have B := mul_le_mul_of_nonneg_left A hm.le
  unfold fee
  exact B.trans_eq (by field_simp)

end RankLogCost

theorem not_condorcet_rank_fixed_log_budget :
    ¬ (∃ g h z e f : ℝ, 0.11 ≤ g ∧ g ≤ 0.61^4 ∧ 0.25 ≤ h ∧ h ≤ 0.75^4 ∧
      0 ≤ z ∧ z ≤ h-0.25 ∧ 0 < e ∧ e ≤ (z/(h-g))^4 ∧
      0 < f ∧ f ≤ ((0.75-h)/(1-h))^4 ∧
      Real.log h ≤ 4*RankLogCost.fee (1-h) (0.75-h) f ∧
      Real.log g ≤ 4*(RankLogCost.fee (h-g) z e +
        RankLogCost.fee (1-h) (0.61-g-z) e)) := by
  rintro ⟨g,h,z,e,f,hg,ug,hh,uh,hz,uz,he,ue,hf,uf,H,G⟩
  have gh : 0 < h-g := by linarith
  have ih : 0 < 1-h := by linarith
  have hy : 0 ≤ 0.75-h := by linarith
  have hsmall : h < 0.305 := by
    by_contra! hn
    have fu : f ≤ 0.169 := by
      have A : (0.75-h)/(1-h) ≤ 0.641 := by
        rw [div_le_iff₀ ih]
        linarith
      exact uf.trans ((pow_le_pow_left₀ (div_nonneg hy ih.le) A 4).trans (by norm_num))
    have Num : (1.427:ℝ)*0.169-1-Real.log 1.427 ≤ -1.341*(1-0.169) := by num_ineq
    have J := RankLogCost.support (r:=1.427) (b:= -1.341) ih hy hf
      (by linarith) (by norm_num) (by linarith only [Num,fu])
    have K : 4*((1.427:ℝ)*(0.75-0.305)-1.341*(1-0.305)) < Real.log 0.305 := by num_ineq
    linarith only [J,K,H,hn,Real.log_le_log (by norm_num : (0:ℝ) < 0.305) hn]
  have eu : e ≤ 0.013 := by
    have A : z/(h-g) ≤ 0.331 := by
      rw [div_le_iff₀ gh]
      linarith
    exact ue.trans ((pow_le_pow_left₀ (div_nonneg hz gh.le) A 4).trans (by norm_num))
  have Num1 : (3.44:ℝ)*0.013-1-Real.log 3.44 ≤ -2.2195*(1-0.013) := by num_ineq
  have Num2 : (1.552:ℝ)*0.013-1-Real.log 1.552 ≤ -1.438*(1-0.013) := by num_ineq
  have Num3 : 4*((3.44:ℝ)*0.055-2.2195*0.195+1.552*0.445-1.438*0.695)
      < Real.log 0.11 := by num_ineq
  have J := RankLogCost.support (r:=3.44) (b:= -2.2195) gh hz he (by linarith)
    (by norm_num) (by linarith only [Num1,eu])
  have B := RankLogCost.support (z:=0.61-g-z) (r:=1.552) (b:= -1.438) ih
    (by linarith) he (by linarith) (by norm_num) (by linarith only [Num2,eu])
  have gp : 0 < g := by linarith
  have V := Real.log_le_sub_one_of_pos (show 0 < 0.11/g by positivity)
  rw [Real.log_div (by norm_num) gp.ne'] at V
  have W : 0.11/g ≤ 1-4*(g-0.11) := by
    rw [div_le_iff₀ gp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hg) (show 0 ≤ 0.25-g by linarith)]
  linarith only [V,W,G,J,B,Num3,hg,hsmall,uz]
