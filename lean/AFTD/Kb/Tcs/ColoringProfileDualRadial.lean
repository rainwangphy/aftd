import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIntegerResidual
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.Tcs.ColoringProfileIntegerRowProduct

/-!
# coloring_profile_dual_radial

Topic: information   Node: 638c82a836e9

Provenance: helper lemma. Scalar certificate for coloring_profile_shared_budget toward coloring_profile_uniform_sunflower_optimal (OP-3937), arXiv:2612.27023, Conjecture VII.14.

For naturals t,c and real 0<z≤ρ with cρ<1, the scalar row and pair dual test coloring_profile_integer_dual_test at ρ implies the same test at z.
-/

namespace ColoringRadial

lemma phi_mul {v L : ℝ} (hL : 1 ≤ L) :
    ColoringHarmonic.phi v ≤ L * ColoringHarmonic.phi (v*L) := by
  have hl : 0 < L := lt_of_lt_of_le zero_lt_one hL
  by_cases hv : v ≤ 0
  · rw [ColoringHarmonic.phi,ColoringHarmonic.phi,if_pos hv,
      if_pos (mul_nonpos_of_nonpos_of_nonneg hv hl.le),mul_one]
    exact hL
  have hv' := lt_of_not_ge hv
  rw [ColoringHarmonic.phi,ColoringHarmonic.phi,if_neg hv,
    if_neg (mul_pos hv' hl).not_ge,
    show L * ((1-Real.exp (-(v*L)))/(v*L)) = (1-Real.exp (-(v*L)))/v by field_simp]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (le_mul_of_one_le_right hv'.le hL))) _) hv'.le

lemma phi_nonneg (v : ℝ) : 0 ≤ ColoringHarmonic.phi v := by
  rw [ColoringHarmonic.phi]
  split_ifs with h
  · exact zero_le_one
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) (by linarith)

lemma chord {s s' u M t L : ℝ} (hs : 0 < s') (hle : s' ≤ s) (hu : 0 < u)
    (hsu : s'+u*L ≤ s+u) (hL : 0 < L) (hM : 0 ≤ M) (hMt : M ≤ t*u) :
    Real.exp (t*Real.log s' + M*L*((Real.log (s'+u*L)-Real.log s')/(u*L))) ≤
    Real.exp (t*Real.log s + M*((Real.log (s+u)-Real.log s)/u)) := by
  have hp : 0 ≤ M/u := div_nonneg hM hu.le
  have hq : 0 ≤ t-M/u := sub_nonneg.mpr ((div_le_iff₀ hu).mpr hMt)
  rw [Real.exp_le_exp]
  calc
    _ = (t-M/u)*Real.log s' + M/u*Real.log (s'+u*L) := by field_simp; ring
    _ ≤ (t-M/u)*Real.log s + M/u*Real.log (s+u) :=
      add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log hs hle) hq)
        (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hsu) hp)
    _ = _ := by field_simp; ring

lemma gap_le {z a : ℝ} {c k : ℕ} (hz : 0 < z) (hk : k < c)
    (hz' : z ≤ a) (ha : a ≤ ((c : ℝ)-k)*z) :
    a + ColoringInteger.gap z a ≤ ((c : ℝ)-k)*z := by
  have ha' := hz.trans_le hz'
  unfold ColoringInteger.gap
  rw [add_max,add_zero]
  refine max_le ha ?_
  by_cases hh : k+1 = c
  · subst c
    push_cast at ha ⊢
    have he : a = z := by linarith only [ha,hz']
    subst a
    field_simp
    linarith
  have hc : (2 : ℝ) ≤ (c : ℝ)-k := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast (show 2 ≤ c-k by omega)
  by_cases hh' : a ≤ 2*z
  · have h1 : z ≤ 2*z^2/a := by rw [le_div_iff₀ ha']; nlinarith
    linarith only [h1,mul_le_mul_of_nonneg_right hc hz.le]
  have h1 : 0 ≤ a-(3*z-2*z^2/a) := by
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hz') (sub_nonneg.mpr (le_of_not_ge hh'))]
  linarith only [ha,h1]

lemma W_le {z a L s S : ℝ} (ha : 0 < a)
    (hL : 1 ≤ L) (hS : S ≤ s) (hs : s ≤ 1)
    (h : S+(a+ColoringInteger.gap z a)*L ≤ s+(a+ColoringInteger.gap z a)) :
    ColoringInteger.W S (z*L) (a*L) ≤ ColoringInteger.W s z a := by
  have hl := zero_lt_one.trans_le hL
  have he : ColoringInteger.gap (z*L) (a*L) = ColoringInteger.gap z a * L := by
    unfold ColoringInteger.gap
    rw [max_mul_of_nonneg _ _ hl.le,zero_mul]
    congr 1
    field_simp
  unfold ColoringInteger.W
  rw [he]
  have hg : 0 ≤ ColoringInteger.gap z a := le_max_left _ _
  linarith only [h,mul_nonneg hg (sub_nonneg.mpr hS),mul_nonneg
    (mul_nonneg hg (sub_nonneg.mpr (hS.trans hs))) (sub_nonneg.mpr hL)]

lemma scaled_cost {s s' a v D D' L W W' : ℝ} (b : ℕ)
    (hs : 0 < s'+a*L) (hle : s'+a*L ≤ s+a) (hL : 1 ≤ L) (hd : 0 < D') (hdd : D' ≤ D)
    (hw : 0 < W') (hw' : W' ≤ W) :
    min (ColoringHarmonic.phi v / (s+a)^b) (min (1/W^b) (1/D)) ≤
    L * min (ColoringHarmonic.phi (v*L) / (s'+a*L)^b) (min (1/W'^b) (1/D')) := by
  have hl := zero_le_one.trans hL
  rw [mul_min_of_nonneg _ _ hl]
  apply min_le_min
  · rw [← mul_div_assoc]
    exact div_le_div₀ (mul_nonneg hl (phi_nonneg _)) (phi_mul hL)
      (pow_pos hs b) (pow_le_pow_left₀ hs.le hle _)
  · rw [mul_min_of_nonneg _ _ hl]
    exact min_le_min
      ((one_div_le_one_div_of_le (pow_pos hw b) (pow_le_pow_left₀ hw.le hw' b)).trans
        (le_mul_of_one_le_left (by positivity) hL))
      ((one_div_le_one_div_of_le hd hdd).trans (le_mul_of_one_le_left (by positivity) hL))

end ColoringRadial

theorem coloring_profile_dual_radial {t c : ℕ} {z ρ : ℝ}
    (hz : 0 < z) (hzρ : z ≤ ρ) (hcρ : c*ρ < 1)
    (ht : coloring_profile_integer_dual_test t c ρ) :
    coloring_profile_integer_dual_test t c z := by
  intro k n m hk hn hm hm' hm'' s X M u D
  let L := ρ/z
  have hL : 1 ≤ L := (one_le_div hz).mpr hzρ
  have hLp := zero_lt_one.trans_le hL
  have he : z*L = ρ := by unfold L; field_simp
  have hck : 0 < (c : ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hX : 0 < X := mul_pos hn' hz
  have hu : 0 < u := lt_min (mul_pos hck hz) hX
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) hz.le
  have hMt : M ≤ t*u := by
    have h1 : (m : ℝ) ≤ (t : ℝ)*n := by
      exact_mod_cast hm'.trans (Nat.mul_le_mul_right n (Nat.sub_le t 1))
    have h2 : (m : ℝ) ≤ (t : ℝ)*((c : ℝ)-k) := by
      have h3 : (m : ℝ) ≤ (t : ℝ)*((c-k : ℕ) : ℝ) := by exact_mod_cast hm''
      rwa [Nat.cast_sub hk.le] at h3
    unfold u M X
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg (α := ℝ) t)]
    exact le_min (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2 hz.le)
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 hz.le)
  let S := 1-((c : ℝ)-k)*ρ
  have hS : 0 < S := by
    unfold S
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (hz.trans_le hzρ).le]
  have hss : S ≤ s := sub_le_sub_left (mul_le_mul_of_nonneg_left hzρ hck.le) _
  have hsu (a : ℝ) (ha : a ≤ u) : S+a*L ≤ s+a := by
    have h1 : a ≤ ((c : ℝ)-k)*z := ha.trans (min_le_left ..)
    have h2 := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hL)
    unfold S s
    rw [← he]
    linarith only [h2]
  let E := Real.exp ((t : ℝ)*Real.log S + M*L*((Real.log (S+u*L)-Real.log S)/(u*L)))
  have hE : 0 < E := Real.exp_pos _
  have hED : E ≤ D := ColoringRadial.chord hS hss hu (hsu u le_rfl) hLp hM hMt
  have hx : (n : ℝ)*ρ = X*L := by unfold X; rw [mul_assoc,he]
  have hmL : (m : ℝ)*ρ = M*L := by unfold M; rw [mul_assoc,he]
  have huL : min (((c : ℝ)-k)*ρ) (X*L) = u*L := by
    unfold u
    rw [min_mul_of_nonneg _ _ hLp.le,mul_assoc ((c : ℝ)-k) z L,he]
  have htest := ht k n m hk hn hm hm' hm''
  dsimp only at htest
  rw [hx,hmL,huL] at htest
  obtain ⟨r,w,l,d,hr,hw,hsum,hbound⟩ := htest
  refine ⟨r,w,L*l,L*d,hr,hw,?_,?_⟩
  · have hcore : (k : ℝ)*z/D ≤ (k : ℝ)*ρ/E :=
      div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (hz.trans_le hzρ).le)
        (mul_le_mul_of_nonneg_left hzρ (Nat.cast_nonneg _)) hE hED
    change (k : ℝ)*ρ/E + r*t + w*((t : ℝ)*(t-1 : ℝ)) + l*(X*L) + d*(M*L) < 1 at hsum
    linarith only [hcore,hsum]
  intro b hb hb' hb1 hb2 a y hy hya ha hj
  have hya' : 0 < y := hz.trans_le hy
  have ha' : 0 < a := hya'.trans_le hya
  have hyL : ρ ≤ y*L := he ▸ mul_le_mul_of_nonneg_right hy hLp.le
  have hjL (hh : b = 2) : ∃ j : ℕ, y*L = j*ρ := by
    obtain ⟨j,hj'⟩ := hj hh
    exact ⟨j,by rw [hj',mul_assoc,he]⟩
  have hhi := hbound b hb hb' hb1 hb2 (a*L) (y*L) hyL
    (mul_le_mul_of_nonneg_right hya hLp.le) (mul_le_mul_of_nonneg_right ha hLp.le) hjL
  rw [show X*L-b*(a*L)+(b-1 : ℝ)*(y*L) = (X-b*a+(b-1 : ℝ)*y)*L by ring] at hhi
  have hw : ColoringInteger.W S ρ (a*L) ≤ ColoringInteger.W s z a := by
    rw [← he]
    apply ColoringRadial.W_le ha' hL hss (by unfold s; exact sub_le_self _ (mul_pos hck hz).le)
    exact hsu _ (le_min (ColoringRadial.gap_le hz hk (hy.trans hya) (ha.trans (min_le_left ..)))
      (by
        have hgap := ColoringRadial.gap_le (c := n) (k := 0) hz (by omega) (hy.trans hya)
          (by rw [Nat.cast_zero,sub_zero]; exact ha.trans (min_le_right ..))
        simpa only [Nat.cast_zero,sub_zero] using hgap))
  refine le_trans (ColoringRadial.scaled_cost b (by positivity : 0 < S+a*L)
    (hsu a ha) hL hE hED (ColoringInteger.pos hS ρ (mul_pos ha' hLp)) hw) (le_trans (mul_le_mul_of_nonneg_left hhi hLp.le) ?_)
  exact le_of_eq (by field_simp)
