import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct

/-!
# coloring_profile_tilt_gap

Topic: information   Node: 6fe403c97e9e

Provenance: helper lemma. Eliminating total residual activity from the sufficient price test for coloring_profile_shared_budget, toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t=255,c=2 there exists a positive z with 2z<1 and z≤(1−z)^255 for which one affine scaling 1+Lnz cannot cover all admissible residual counts with 259 incidences and zero common letters in the stated scalar test. The test allows nonnegative row and pair charges and any linear incidence charge. This is a failure of the certificate.
-/

theorem coloring_profile_tilt_gap :
    ∃ z : ℝ, 0 < z ∧ 2*z < 1 ∧ z ≤ (1-z)^255 ∧
      let s := 1-2*z
      let D := Real.sqrt (s^251)
      ¬ ∃ r w d L : ℝ, 0 ≤ r ∧ 0 ≤ w ∧ 0 ≤ L ∧
        255*r + (255*254)*w + d*(259*z) < 1 ∧
        ∀ n b : ℕ, 1 ≤ n → 2 ≤ b → b < 255 →
          b + 2*(n-1) ≤ 259 → 259 ≤ b+254*(n-1) →
          ∀ a y : ℝ, z ≤ y → y ≤ a → a ≤ min (2*z) (n*z) →
          (b = 2 → ∃ i : ℕ, y = i*z) →
          let X := (n : ℝ)*z
          let v := X-b*a+((b : ℝ)-1)*y
          (1+L*X)*min (ColoringHarmonic.phi v / (s+a)^b)
            (min (1/(ColoringInteger.W s z a)^b) (1/D)) ≤
              r*(b/a)+w*((b : ℝ)*(b-1 : ℝ)/y)+L+d*b := by
  let z : ℝ := 4017/250000
  let s := 1-2*z
  let D := Real.sqrt (s^251)
  refine ⟨z,by norm_num [z],by norm_num [z],by norm_num [z],?_⟩
  dsimp only
  rintro ⟨r,w,d,L,_,hw,hL,hbudget,hp⟩
  have hD : 301/5 ≤ 1/D := by
    have hs : 0 < s := by norm_num [s,z]
    have hd : 0 < D := Real.sqrt_pos.2 (pow_pos hs _)
    rw [le_div_iff₀ hd]
    have hq : D^2 = s^251 := Real.sq_sqrt (by positivity)
    have ht : s^251 < (5/301 : ℝ)^2 := by norm_num [s,z]
    have hh : D < 5/301 := lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hq.trans_lt ht)
    linarith only [hh]
  have short : 18/25 ≤ min (ColoringHarmonic.phi (46*z-2*(2*z)+(2-1)*z)/(s+2*z)^2)
      (min (1/(ColoringInteger.W s z (2*z))^2) (1/D)) := by
    refine le_min ?_ (le_min ?_ (by linarith only [hD]))
    · norm_num [ColoringHarmonic.phi,s,z]
      num_ineq
    · norm_num [ColoringInteger.W,ColoringInteger.gap,s,z]
  have long : 301/5 ≤ min (ColoringHarmonic.phi (3*z-254*z+(254-1)*z)/(s+z)^254)
      (min (1/(ColoringInteger.W s z z)^254) (1/D)) := by
    refine le_min ?_ (le_min ?_ hD)
    · norm_num [ColoringHarmonic.phi,s,z]
      num_ineq
    · norm_num [ColoringInteger.W,ColoringInteger.gap,s,z]
  have ha := hp 46 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (2*z) z le_rfl (by norm_num [z]) (by norm_num [z]) (fun _ => ⟨1,by simp⟩)
  have hb := hp 3 254 (by decide) (by decide) (by decide) (by decide) (by decide)
    z z le_rfl le_rfl (by norm_num [z]) (by intro; contradiction)
  have hz : 0 < z := by norm_num [z]
  simp only [Nat.cast_ofNat] at ha hb
  have h1 := (mul_le_mul_of_nonneg_left short (show 0 ≤ 1+L*(46*z) by positivity)).trans ha
  have h2 := (mul_le_mul_of_nonneg_left long (show 0 ≤ 1+L*(3*z) by positivity)).trans hb
  norm_num [z] at hbudget h1 h2
  linarith only [h1,h2,hbudget,hw,hL]
