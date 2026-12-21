import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileDualOfTilt
import AFTD.Kb.Tcs.ColoringProfileChordMonotone
import AFTD.Kb.Tcs.ColoringProfileDualOfAlgebraic
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct
import AFTD.Kb.Tcs.ColoringProfileRationalDiscount

/-!
# coloring_profile_tilt_cut_gap

Topic: information   Node: c00cf49674ef

Provenance: helper lemma. Scalar certificates and sparse residual rows toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

There is a positive z with 6z<1 and xz≤(1−(6−x)z)^13 at every natural x<6 for which coloring_profile_tilt_test 13 6 z fails, regardless of the cut. The relaxation loses the lower endpoint of the count interval.
-/

namespace ColoringTilt

lemma secant_ceiling {j : ℕ} {D s z : ℝ} (hz : 0 < z) (hs : 0 < s)
    (he : s+6*z = 1) (hj : 6 ≤ j) (hd : 0 < D)
    (hp : D^j*s^32 ≤ (s^13)^j*(s+j*z)^32)
    {E : ℝ} (hE : 0 < E) (h : s^46 ≤ E^6) : D ≤ E := by
  have hc := ColoringRational.chord_comparison hs hz (by omega : 0 < j) hd hp
  have hl : 6*z ≤ (j : ℝ)*z :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hz.le
  refine hc.trans ((coloring_profile_chord_monotone 13 hs (by positivity) hl (by positivity)).trans ?_)
  rw [← Real.log_le_log_iff (Real.exp_pos _) hE,Real.log_exp,he,Real.log_one]
  have hlog := Real.log_le_log (by positivity) h
  rw [Real.log_pow,Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hlog hz.le,hlog]

end ColoringTilt

theorem coloring_profile_tilt_cut_gap :
    ∃ z : ℝ, 0 < z ∧ 6*z < 1 ∧
      (∀ x : ℕ, x < 6 → (x : ℝ)*z ≤ (1-(6-x : ℝ)*z)^13) ∧
      ¬ coloring_profile_tilt_test 13 6 z := by
  let z : ℝ := 2149823/50000000
  let s := 1-6*z
  let E : ℝ := 101514/1000000
  have hz : 0 < z := by norm_num [z]
  have hs : 0 < s := by norm_num [s,z]
  refine ⟨z,hz,by norm_num [z],?_,?_⟩
  · intro x hx
    interval_cases x <;> norm_num [z]
  intro htest
  obtain ⟨cut,hcut,hi⟩ := htest 0 32 (by decide) (by decide) (by decide)
  obtain ⟨l,u,hl,hu,hlu⟩ : ∃ l u : ℕ, l ≤ 11 ∧ 11 ≤ u ∧
      (l = 1 ∧ u = cut ∨ l = cut+1 ∧ u = 32/2) := by
    by_cases hc : 11 ≤ cut
    · exact ⟨1,cut,by decide,hc,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨cut+1,32/2,by omega,by decide,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨j,D,B,r,w,d,L,_,hj,hd,hp,hB,hr,hw,hL,hpay,h⟩ := hi l u hlu (hl.trans hu)
  simp only [Nat.cast_ofNat,Nat.cast_zero,zero_mul,zero_div,sub_zero] at hp hB hpay h
  have hj6 : 6 ≤ j := by omega
  have hE := ColoringTilt.secant_ceiling hz hs (by unfold s; ring) hj6 hd hp
    (show 0 < E by norm_num [E]) (by norm_num [s,z,E])
  have hjz := mul_le_mul_of_nonneg_right (by exact_mod_cast hj6 : (6 : ℝ) ≤ j) hz.le
  have huz := mul_le_mul_of_nonneg_right (by exact_mod_cast hu : (11 : ℝ) ≤ u) hz.le
  have ht (b : ℕ) (hb : 2 ≤ b) (hb' : b ≤ 12) (a y X p : ℝ)
      (hy : z ≤ y) (hya : y ≤ a) (ha : a ≤ 6*z) (hx : a ≤ X) (hu' : X ≤ 11*z)
      (hi' : b = 2 → ∃ i : ℕ, y = i*z)
      (hlo : p ≤ min (ColoringHarmonic.phi (X-b*a+((b : ℝ)-1)*y)/(s+a)^b)
        (min (1/(ColoringInteger.W s z a)^b) (1/E))) :
      p*(1+L*X) ≤ r*(b/a)+w*((b : ℝ)*(b-1 : ℝ)/y)+L*B+d*b := by
    have hX := (hz.trans_le (hy.trans hya)).trans_le hx
    have hXU : X ≤ min (u*z) ((32*z-((b : ℝ)-2)*z)/2) := by
      apply le_min (hu'.trans huz)
      have hb12 : (b : ℝ) ≤ 12 := by exact_mod_cast hb'
      refine hu'.trans (le_trans (b := (32*z-(12-2)*z)/2) (le_of_eq (by ring)) ?_)
      exact div_le_div_of_nonneg_right (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (sub_le_sub hb12 (le_refl (2 : ℝ))) hz.le) _) (by norm_num)
    have hloc := h b hb (by omega) (by omega) (by omega) a y hy hya
      (ha.trans hjz) (hx.trans hXU) hi'
    exact (le_div_iff₀ (by positivity : 0 < 1+L*X)).mp (hlo.trans
      (ColoringTilt.point hs (hz.trans_le (hy.trans hya)) hd hE hL hb hya hX.le hXU hloc))
  have h1 := ht 2 (by decide) (by decide) (1958/10000) (2*z) (2*(1958/10000)-2*z)
    (11369/10000) (by norm_num [z]) (by norm_num [z]) (by norm_num [z]) (by norm_num [z])
    (by norm_num [z]) (fun _ => ⟨2,by simp⟩) (by
      norm_num [ColoringHarmonic.phi,ColoringInteger.W,ColoringInteger.gap,z,s,E])
  have h2 := ht 12 (by decide) (by decide) (832/10000) (633/10000)
    (12*(832/10000)-11*(633/10000)+177/5000) (24627/2500)
    (by norm_num [z]) (by norm_num) (by norm_num [z]) (by norm_num)
    (by norm_num [z]) (by intro; contradiction) (by
      norm_num [ColoringHarmonic.phi,ColoringInteger.W,ColoringInteger.gap,z,s,E]
      num_ineq)
  norm_num [z] at h1 h2 hpay
  linarith only [h1,h2,hpay,hB,hr,hw,hL,mul_le_mul_of_nonneg_left hB hL]
