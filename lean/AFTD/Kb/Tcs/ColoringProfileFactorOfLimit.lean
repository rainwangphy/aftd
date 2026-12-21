import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.ColoringProfileFactorPair
import AFTD.Kb.Tcs.ColoringProfileDualRadial
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge

/-!
# coloring_profile_factor_of_limit

Topic: information   Node: bcc9793d19c8

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Suppose z>0 and cz≤R<1. The continuous factor limit test at R and M implies the factor test on the integer grid at z and M.
-/

def coloring_profile_factor_limit (t : ℕ) (R M : ℝ) : Prop :=
  let s := 1-R
  ∃ r w d L : ℝ, 0 ≤ r ∧ 0 ≤ w ∧ 0 ≤ L ∧ r*t+w*((t : ℝ)*(t-1 : ℝ))+d*M ≤ 1 ∧
    ∀ b : ℕ, 2 ≤ b → b ≤ t →
    ∀ a y X : ℝ, 0 < y → y ≤ a → s+a ≤ 1 →
      b*(a/(s+a)) ≤ M → M ≤ b*(a/(s+a))+((t : ℝ)-b)*R →
      a ≤ X → X ≤ M/2 →
      let price := (1+L*X)*(ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y)/(s+a)^b)
      let cap := b*(r*a⁻¹+d*(s+a)⁻¹)+w*((b : ℝ)*(b-1 : ℝ)/y)+L
      price ≤ cap ∧ (b < t → price < cap)

namespace ColoringFactor

lemma contract {b : ℕ} {q h u X : ℝ} (hb : 2 ≤ b)
    (hu : 0 < u) (hu1 : u ≤ 1) (hq : 0 < q) (hh : 0 ≤ h) (hhb : h ≤ b) :
    ColoringHarmonic.phi (X-h)/q^b ≤ u*(ColoringHarmonic.phi (X-u*h)/(u*q)^b) := by
  have h1 : 0 < u*q := mul_pos hu hq
  have h2 := ColoringHarmonic.shifted_mono
    (sub_le_sub_left (mul_le_of_le_one_left hh hu1) X)
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hx : ((u*q)^b)*Real.exp ((X-u*h)/2) ≤ u*q^b * Real.exp ((X-h)/2) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by positivity)
      (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_exp,
      Real.log_pow,Real.log_mul hu.ne' hq.ne',Real.log_mul hu.ne' (by positivity),Real.log_pow]
    linarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hu)
      (show 0 ≤ (b : ℝ)-1 by linarith),mul_nonneg (sub_nonneg.mpr hu1)
        (show 0 ≤ 2*((b : ℝ)-1)-h by linarith)]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.exp_pos ((X-h)/2))
  linarith only [mul_le_mul_of_nonneg_right h2 (pow_nonneg h1.le b),
    mul_le_mul_of_nonneg_left hx (ColoringRadial.phi_nonneg (X-u*h))]

end ColoringFactor

theorem coloring_profile_factor_of_limit {t c : ℕ} {z M R : ℝ}
    (hz : 0 < z) (hR : c*z ≤ R) (hR1 : R < 1)
    (htest : coloring_profile_factor_limit t R M) :
    coloring_profile_factor_test t c z M := by
  obtain ⟨r,w,d,L,hr,hw,hL,hbudget,hlocal⟩ := htest
  refine ⟨r,w,d,L,hr,hw,hL,hbudget,?_⟩
  intro b hb hbt a y X hzy hya hsa _ he hcap _ hax hu
  let s := 1-(c : ℝ)*z
  have hs : 0 < s := sub_pos.mpr (hR.trans_lt hR1)
  let u := (1-R)/s
  have up : 0 < u := div_pos (sub_pos.mpr hR1) hs
  have u1 : u ≤ 1 := (div_le_one hs).mpr (sub_le_sub_left hR 1)
  have us : u*s = 1-R := div_mul_cancel₀ _ hs.ne'
  have hy := hz.trans_le hzy
  have ha := hy.trans_le hya
  let q := s+a
  have hq : 0 < q := add_pos hs ha
  have uq : 1-R+u*a = u*q := by unfold q; rw [mul_add,us]
  have uqa : u*a/(1-R+u*a) = a/q := by rw [uq,mul_div_mul_left _ _ up.ne']
  have hbt' : (b : ℝ) ≤ t := by exact_mod_cast hbt
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hux : X ≤ M/2 := by
    have hl : 2 ≤ (b : ℝ)/q :=
      hb'.trans ((le_div_iff₀ hq).mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hsa))
    exact hu.trans (div_le_div_of_nonneg_right (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr hl) hz.le)) (by norm_num))
  have hnew := hlocal b hb hbt (u*a) (u*y) X (by positivity) (mul_le_mul_of_nonneg_left hya up.le)
    (by rw [uq]; exact (mul_le_of_le_one_left hq.le u1).trans hsa)
    (by rw [uqa]; exact he)
    (by rw [uqa]; exact hcap.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (by simpa using hR) (sub_nonneg.mpr hbt')) _))
    ((mul_le_of_le_one_left ha.le u1).trans hax) hux
  let H := (b : ℝ)*a-((b : ℝ)-1)*y
  have hH : 0 ≤ H := by
    unfold H
    linarith only [mul_le_mul_of_nonneg_left hya (Nat.cast_nonneg (α := ℝ) b),hy]
  have hHb : H ≤ b := by
    unfold H
    exact (sub_le_self _ (mul_nonneg (by linarith) hy.le)).trans
      (mul_le_of_le_one_right (Nat.cast_nonneg _) (by unfold s at hs; linarith only [hsa,hs]))
  let C := r*a⁻¹+d*q⁻¹
  refine ⟨C,r*(q/a)^2+d,?_,?_⟩
  · intro j hj hj'
    have hx : 0 < (j : ℝ)*z := by positivity
    have h := ColoringFactor.inverse_line hs ha hx
    change C+(r*(q/a)^2+d)*((s+j*z)⁻¹-q⁻¹) ≤ r*(j*z)⁻¹+d*(s+j*z)⁻¹
    unfold C q
    linarith only [mul_le_mul_of_nonneg_left h hr]
  let price := (1+L*X)*(ColoringHarmonic.phi (X-u*H)/(u*q)^b)
  let cap := (b : ℝ)*(r*(u*a)⁻¹+d*(u*q)⁻¹)+w*((b : ℝ)*(b-1 : ℝ)/(u*y))+L
  dsimp only at hnew
  rw [uq,show X-b*(u*a)+((b : ℝ)-1)*(u*y) = X-u*H by unfold H; ring] at hnew
  have hprice : (1+L*X)*(ColoringHarmonic.phi (X-b*a+((b : ℝ)-1)*y)/q^b) ≤ u*price := by
    rw [show X-b*a+((b : ℝ)-1)*y = X-H by unfold H; ring]
    unfold price
    rw [mul_left_comm u]
    exact mul_le_mul_of_nonneg_left (ColoringFactor.contract hb up u1 hq hH hHb)
      (add_nonneg zero_le_one (mul_nonneg hL (ha.le.trans hax)))
  have hcost : u*cap ≤ b*C+w*((b : ℝ)*(b-1 : ℝ)/y)+L := by
    have heq : u*cap = b*C+w*((b : ℝ)*(b-1 : ℝ)/y)+u*L := by
      unfold C cap
      field_simp
    rw [heq]
    exact add_le_add_right (mul_le_of_le_one_left hL u1) _
  exact ⟨hprice.trans ((mul_le_mul_of_nonneg_left hnew.1 up.le).trans hcost),
    fun hl => hprice.trans_lt ((mul_lt_mul_of_pos_left (hnew.2 hl) up).trans_le hcost)⟩
