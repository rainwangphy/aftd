import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorNear
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDense
import AFTD.Kb.Tcs.ColoringProfileFactorLimitNear
import AFTD.Kb.Tcs.ColoringProfileFactorCutoff
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.ColoringProfileFactorDual

/-!
# coloring_profile_factor_wide

Topic: information   Node: 913ba37b396b

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For 23≤t<256 and c≥1000, any positive z with cz<1 satisfying the integer core inequalities passes the factor test at every mass in [51/50,tcz].
-/

set_option maxHeartbeats 3000000

theorem coloring_profile_factor_wide {t c : ℕ} {z M : ℝ}
    (ht : 23 ≤ t) (ht' : t < 256) (hc : 1000 ≤ c)
    (hz : 0 < z) (hcz : c*z < 1)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t)
    (hm : 51/50 ≤ M) (hm' : M ≤ t*(c*z)) :
    coloring_profile_factor_test t c z M := by
  have ht4' : 4 ≤ t := by omega
  rcases le_or_gt M (23/20) with hm0|hm0
  · exact coloring_profile_factor_near ht4' ht' hc hz hcz hcore hm hm0
  have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht1 : 0 < ((t-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < t-1 by omega)
  let p := ((t : ℝ)⁻¹)^(1/((t-1 : ℕ) : ℝ))
  let R := (t*(1-p)+p+1/10000)/(t : ℝ)
  have hT : t*R=t*(1-p)+p+1/10000 := mul_div_cancel₀ _ ht0.ne'
  have hp : 0 < p := by unfold p; positivity
  have he : t*p^(t-1)=1 := by
    unfold p
    rw [← Real.rpow_mul_natCast (by positivity),div_mul_cancel₀ _ ht1.ne',Real.rpow_one,
      mul_inv_cancel₀ ht0.ne']
  obtain ⟨hp',hr,hmin,hmax,_⟩ := coloring_profile_factor_limit_near ht4' ht' hp he hT
    (show (51:ℝ)/50 ≤ 51/50 from le_rfl) (by norm_num)
  have ht4 : (4 : ℝ) ≤ t := by exact_mod_cast ht4'
  have ht5 : (t : ℝ) ≤ 255 := by exact_mod_cast (show t ≤ 255 by omega)
  have hR0 : 0 < R := pos_of_mul_pos_right (by linarith only [hmin]) ht0.le
  have hpow : t*p^t=p := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ t),pow_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t),← mul_assoc,he,one_mul]
  suffices hR : (c:ℝ)*z ≤ R from
    coloring_profile_factor_of_limit hz hR hr
      (coloring_profile_factor_limit_dense ht ht' hp he hT hm0
        (hm'.trans (mul_le_mul_of_nonneg_left hR ht0.le)))
  refine coloring_profile_factor_cutoff ht4' (by decide) hc hp he.ge hr ?_ ?_ hz hcz hcore
  · have h1 := mul_le_mul hmax hmax (mul_pos ht0 hR0).le (by norm_num)
    have h2 : t*R*(t*R) ≤ 100*p := by linarith only [h1,hp']
    push_cast
    field_simp
    apply le_of_mul_le_mul_left _ ht0
    linarith only [h2,congrArg (fun x : ℝ => x*p) hT,congrArg (fun x : ℝ => x*p) hpow]
  push_cast
  field_simp
  apply le_of_mul_le_mul_left _ ht0
  have h1 : (t : ℝ)^2 ≤ 255^2 := pow_le_pow_left₀ ht0.le ht5 2
  have h2 : 3/5* (3/5) ≤ p*p := mul_le_mul hp' hp' (by norm_num) hp.le
  linarith only [h1,congrArg (fun x : ℝ => x*p) hpow,
    mul_le_mul_of_nonneg_left ht4 (mul_pos hp hp).le,h2]
