import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorWindow
import AFTD.Kb.Tcs.ColoringProfileFactorBand
import AFTD.Kb.Tcs.ColoringProfileFactorFull

/-!
# coloring_profile_factor_interval

Topic: information   Node: 52dfc9b3543a

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For N≤t≤U, 4≤t, z>0, cz<1, tcz>21/10, tz≤51/50 and all integer core tests, the stated rational band conditions together with U exp(x−W)<x at x=2/3,4/3 and the exponential endpoint bound imply a factor slope exists for t,cz.
-/

namespace ColoringFactor

lemma exp_bound {t : ℕ} {x W U : ℝ} (ht : 0 < (t : ℝ))
    (hu : (t : ℝ) ≤ U) (hw : W ≤ t) (hx : 0 ≤ x)
    (h : U*Real.exp (x-W) < x) :
    t*(1+(x-W)/t)^t < x := by
  have hq : 0 ≤ 1+(x-W)/t := by
    have hq' : -1 ≤ (x-W)/t := (le_div_iff₀ ht).mpr (by linarith)
    linarith only [hq']
  have h1 := pow_le_pow_left₀ hq ((add_comm _ _).le.trans (Real.add_one_le_exp _)) t
  rw [← Real.exp_nat_mul,mul_div_cancel₀ _ ht.ne'] at h1
  exact (mul_le_mul hu h1 (pow_nonneg hq _) (ht.le.trans hu)).trans_lt h

lemma exp_endpoint {t : ℕ} {K N U : ℝ} (hn : 4 ≤ N) (hnt : N ≤ t) (htu : (t : ℝ) ≤ U)
    (hk : K*(51/50) < 1)
    (h : Real.exp ((51/50)*(1/N-1))*(1-(51/50)/U+(51/50)/(1-K*(51/50))) ≤ 1) :
    (1-(51/50)/(t : ℝ))^t+(51/50)*(1-(51/50)/(t : ℝ))^(t-1)/(1-K*(51/50)) ≤ 1 := by
  have hn0 : 0 < N := by linarith
  have ht := hn0.trans_le hnt
  have ht1 : 1 ≤ t := by exact_mod_cast (show (1 : ℝ) ≤ t by linarith)
  have hq : 0 ≤ 1-(51/50)/(t : ℝ) := sub_nonneg.mpr ((div_le_one ht).mpr (by linarith))
  have hq' : 1-(51/50)/(t : ℝ) ≤ Real.exp (-((51/50)/(t : ℝ))) := by
    linarith only [Real.add_one_le_exp (-((51/50)/(t : ℝ)))]
  have h1 := pow_le_pow_left₀ hq hq' (t-1)
  rw [← Real.exp_nat_mul,Nat.cast_sub ht1,Nat.cast_one,
    show ((t : ℝ)-1)*(-((51/50)/(t : ℝ))) = 51/50*(1/t-1) by field_simp; ring] at h1
  have h2 := h1.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (one_div_le_one_div_of_le hn0 hnt) 1) (by norm_num : (0 : ℝ) ≤ 51/50)))
  have h3 := sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 51/50) ht htu) 1
  have h4 := mul_le_mul h2 h3 hq (Real.exp_pos _).le
  rw [← pow_succ,Nat.sub_add_cancel ht1] at h4
  rw [mul_add,← mul_div_assoc,mul_comm _ (51/50)] at h
  exact (add_le_add h4 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2
    (by norm_num : (0 : ℝ) ≤ 51/50)) (sub_nonneg.mpr hk.le))).trans h

end ColoringFactor

theorem coloring_profile_factor_interval {t c : ℕ} {z N U W δ A : ℝ}
    (ht : 4 ≤ t) (hz : 0 < z) (hcz : c*z < 1)
    (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t)
    (hn : 4 ≤ N) (hnt : N ≤ t) (htu : (t : ℝ) ≤ U)
    (hw : W ≤ N) (hw7 : W ≤ 7) (hd : 1/25 < δ) (hd' : δ ≤ 13/20) (hA : 0 ≤ A)
    (hc : 2*W^2-2*N+δ*(N-4)-2/25*(W-2) ≤ A*(W-2))
    (hf : A^2*(W-2) < 8*(δ-1/25)*(W-δ+(N-1/50)*(W-2)))
    (h1 : U*Real.exp (2/3-W) < 2/3)
    (h2 : U*Real.exp (2*(2/3)-W) < 2*(2/3)) :
    let K := (W-2)/(2*W-2-δ)
    2*K*N ≤ N-1 → K*(51/50) < 1 → Real.exp ((51/50)*(1/N-1))*(1-(51/50)/U+(51/50)/(1-K*(51/50))) ≤ 1 →
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  intro K hK hK' hend
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hw' := hw.trans hnt
  have hW := coloring_profile_factor_window ht hz hcz (by linarith) (by norm_num : (0 : ℝ) < 2/3)
    (by norm_num) hw' (by linarith only [hu]) hcore
    (ColoringFactor.exp_bound ht0 htu hw' (by norm_num) h1)
    (ColoringFactor.exp_bound ht0 htu hw' (by norm_num) h2)
  exact coloring_profile_factor_band hn hnt hT hW.le hw hw7 hd hd' hA hc hf hK
    (ColoringFactor.exp_endpoint hn hnt htu hK' hend)
