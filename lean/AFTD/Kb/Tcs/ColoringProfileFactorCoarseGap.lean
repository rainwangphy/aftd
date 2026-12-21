import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileIntegerRadius
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfilePairCharge

/-!
# coloring_profile_factor_coarse_gap

Topic: information   Node: 7d7a09b8efa0

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

There exists a tight radius z>0 for t=255,c=2, with 2z<1 and z=(1−z)^255, where the coarse factor test fails at M=255z/(1−z) between 1 and 510z. The coarse test replaces b/(s+a) by b in the count ceiling.
-/

def coloring_profile_factor_coarse (t c : ℕ) (z M : ℝ) : Prop :=
  let s := 1-(c : ℝ)*z
  ∃ r w d L : ℝ, 0 ≤ r ∧ 0 ≤ w ∧ 0 ≤ L ∧ r*t+w*((t : ℝ)*(t-1 : ℝ))+d*M ≤ 1 ∧
    ∀ b : ℕ, 2 ≤ b → b ≤ t →
    ∀ a y X : ℝ, z ≤ y → y ≤ a → s+a ≤ 1 → (b = 2 → ∃ j : ℕ, y = j*z) →
      b*(a/(s+a)) ≤ M → M ≤ b*(a/(s+a))+((t : ℝ)-b)*(1-s) →
      2*z ≤ X → a ≤ X → X ≤ (M-((b : ℝ)-2)*z)/2 →
      ∃ C p : ℝ, (∀ j : ℕ, 0 < j → j ≤ c →
        C+p*((s+j*z)⁻¹-(s+a)⁻¹) ≤ r*(j*z)⁻¹+d*(s+j*z)⁻¹) ∧
      let price := (1+L*X)*(ColoringHarmonic.phi (X-b*a+(b-1 : ℝ)*y)/(s+a)^b)
      let cap := b*C+w*((b : ℝ)*(b-1 : ℝ)/y)+L
      price ≤ cap ∧ (b < t → price < cap)


lemma ColoringFactor.phi_161 : 9919/10000 ≤ ColoringHarmonic.phi (161/10000) := by
  norm_num [ColoringHarmonic.phi]
  num_ineq

theorem coloring_profile_factor_coarse_gap :
    ∃ z : ℝ, 0 < z ∧ 2*z < 1 ∧ z = (1-z)^255 ∧
      let M := 255*(z/(1-z))
      1 < M ∧ M ≤ 255*(2*z) ∧ ¬coloring_profile_factor_coarse 255 2 z M := by
  obtain ⟨z,hz,hz2,hcore,x,hx,he⟩ := coloring_profile_integer_radius 255 2 (by decide) (by decide)
  norm_num at hz2
  have heq : z = (1-z)^255 := by
    interval_cases x
    · rw [Nat.cast_zero,zero_mul,sub_zero,Nat.cast_ofNat] at he
      exact ((pow_pos (sub_pos.mpr hz2) 255).ne' he.symm).elim
    rw [Nat.cast_one,one_mul,Nat.cast_ofNat,show (2 : ℝ)-1=1 by norm_num,one_mul] at he
    exact he
  have hlo : 16/1000 ≤ z := by
    by_contra! hh
    have hg := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1-16/1000) (sub_le_sub_left hh.le 1) 255
    exact hh.not_ge (le_trans (by norm_num) (hg.trans heq.ge))
  have hhi : z ≤ 161/10000 := by
    by_contra! hh
    have hg := pow_le_pow_left₀ (show 0 ≤ 1-z by linarith only [hz2]) (sub_le_sub_left hh.le 1) 255
    exact hh.not_ge (heq.le.trans (hg.trans (by norm_num)))
  let q := 1-z
  let M := 255*(z/q)
  have hq : 0 < q := by unfold q; linarith only [hz2]
  have hq1 : q ≤ 1 := sub_le_self _ hz.le
  have hq2 : 1/2 < q := by unfold q; linarith only [hz2]
  have hm1 : 1 < M := by
    unfold M
    rw [← mul_div_assoc,lt_div_iff₀ hq]
    linarith only [hlo,hq1]
  have hm2 : z/q ≤ 2*z := (div_le_iff₀ hq).mpr (by
    linarith only [mul_le_mul_of_nonneg_left hq2.le hz.le])
  refine ⟨z,hz,hz2,heq,hm1,mul_le_mul_of_nonneg_left hm2 (by norm_num),?_⟩
  rintro ⟨r,w,d,L,hr,hw,hL,hbudget,htest⟩
  simp only [Nat.cast_ofNat] at hbudget
  change r*255+w*(255*(255-1))+d*M ≤ 1 at hbudget
  have hX : 2*z ≤ (M-(255-2)*z)/2 := by
    unfold M q
    have hq' : 0 < 1-z := by linarith only [hz2]
    field_simp
    linarith only [hlo]
  have hX' : 2*z ≤ (M-(2-2)*z)/2 := by linarith only [hm1,hhi]
  have hsup : 1-(↑(2 : ℕ) : ℝ)*z+z=q := by unfold q; push_cast; ring
  have hf (b : ℕ) (hb : 2 ≤ b) (hb' : b ≤ 255)
      (hu : 2*z ≤ (M-((b : ℝ)-2)*z)/2) :
      (1+2*(L*z))*(z*ColoringHarmonic.phi z/q^b) ≤
        b*(r+d*(z/q))+w*((b : ℝ)*(b-1 : ℝ))+L*z := by
    have hb0 : (b : ℝ) ≤ 255 := by exact_mod_cast hb'
    have h1 : (b : ℝ)*(z/q) ≤ M := mul_le_mul_of_nonneg_right hb0 (by positivity)
    have h2 : M ≤ b*(z/q)+(255-(b : ℝ))*(2*z) := by
      unfold M
      linarith only [mul_le_mul_of_nonneg_left hm2 (sub_nonneg.mpr hb0)]
    obtain ⟨C,p,hline,hcap⟩ := htest b hb hb' z z (2*z) le_rfl le_rfl
      (by rw [hsup]; exact hq1) (fun _ => ⟨1,by simp⟩)
      (by rw [hsup]; exact h1) (by rw [hsup,sub_sub_cancel]; norm_num; exact h2)
      le_rfl (by linarith only [hz]) hu
    have hc := hline 1 (by decide) (by decide)
    rw [Nat.cast_one,one_mul,hsup,sub_self,mul_zero,add_zero] at hc
    have hcap' := hcap.1
    rw [hsup,show 2*z-b*z+((b : ℝ)-1)*z = z by ring] at hcap'
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hcap' hz.le).trans ?_)
    · ring
    rw [add_mul,add_mul,mul_assoc w,div_mul_cancel₀ _ hz.ne']
    have hC := mul_le_mul_of_nonneg_right hc hz.le
    rw [add_mul,mul_assoc r,inv_mul_cancel₀ hz.ne',mul_one] at hC
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) b)]
  have hp : 9919/10000 ≤ ColoringHarmonic.phi z := by
    refine le_trans ?_ (ColoringPairs.anti hhi)
    exact ColoringFactor.phi_161
  have hshort : 16/1000 ≤ z*ColoringHarmonic.phi z/q^2 := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (mul_le_mul hlo hp (by norm_num) hz.le)
    have h1 : q^2 ≤ (1-16/1000 : ℝ)^2 := pow_le_pow_left₀ hq.le (sub_le_sub_left hlo 1) 2
    linarith only [h1]
  have hlong : 9919/10000 ≤ z*ColoringHarmonic.phi z/q^255 := by
    rw [show q^255=z from heq.symm,mul_comm,mul_div_cancel_right₀ _ hz.ne']
    exact hp
  have hpos : 0 ≤ 1+2*(L*z) := by positivity
  have h1 := (mul_le_mul_of_nonneg_left hshort hpos).trans (hf 2 le_rfl (by decide) (by simpa using hX'))
  have h2 := (mul_le_mul_of_nonneg_left hlong hpos).trans (hf 255 (by decide) le_rfl (by simpa using hX))
  norm_num only [Nat.cast_ofNat] at h1 h2
  unfold M at hbudget
  linarith only [h1,h2,hbudget,hw]
