import AFTD.Prelude

/-!
# dv_sp_schmidt_loss_power_ratio_strict

Topic: quantum_mechanics   Node: 81b5aeaeb3eb

Provenance: helper lemma.

For s>1 and 0<x<y, the Schmidt logarithmic loss at sx divided by that at x is strictly greater than the corresponding ratio at y.
-/

namespace DvSpSchmidtLossWork

open Set

theorem strict_anti_scaled_ratio_of_elasticity
    (f d : ℝ → ℝ)
    (hpos : ∀ x, 0 < x → 0 < f x)
    (hderiv : ∀ x, 0 < x → HasDerivAt f (d x) x)
    (helast : StrictMonoOn (fun x => -x * d x / f x) (Ioi 0))
    (s : ℝ) (hs : 1 < s) :
    StrictAntiOn (fun x => f (s*x) / f x) (Ioi 0) := by
  have hs0 : 0 < s := by linarith
  have hcalc : ∀ x, 0 < x →
      HasDerivAt (fun t => f (s*t)/f t)
        ((s*d (s*x)*f x - f (s*x)*d x)/(f x)^2) x := by
    intro x hx
    have hsx : 0 < s*x := mul_pos hs0 hx
    have hchain := (hderiv (s*x) hsx).comp x ((hasDerivAt_id x).const_mul s)
    have hquot := hchain.div (hderiv x hx) (ne_of_gt (hpos x hx))
    have heq : (s*d (s*x)*f x - f (s*x)*d x)/(f x)^2 =
        (d (s*x)*(s*1)*f x - (f ∘ (fun t : ℝ => s*t)) x*d x)/(f x)^2 := by
      simp only [Function.comp_apply, mul_one, mul_comm s (d (s*x))]
    rw [heq]
    exact hquot
  have hsign : ∀ x, 0 < x →
      (s*d (s*x)*f x - f (s*x)*d x)/(f x)^2 < 0 := by
    intro x hx
    have hsx : 0 < s*x := mul_pos hs0 hx
    have hlt : x < s*x := by nlinarith
    have he := helast (show x ∈ Ioi (0:ℝ) from hx) (show s*x ∈ Ioi (0:ℝ) from hsx) hlt
    have he' : (-x*d x)*f (s*x) < (-(s*x)*d (s*x))*f x :=
      (div_lt_div_iff₀ (hpos x hx) (hpos (s*x) hsx)).mp he
    have hm : x*(s*d (s*x)*f x - f (s*x)*d x) < 0 := by nlinarith [he']
    have hn : s*d (s*x)*f x - f (s*x)*d x < 0 := by
      by_contra h
      have := mul_nonneg hx.le (le_of_not_gt h)
      linarith
    exact div_neg_of_neg_of_pos hn (sq_pos_of_pos (hpos x hx))
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
  · intro x hx
    exact (hcalc x hx).continuousAt.continuousWithinAt
  · intro x hx
    have hx' : 0 < x := by simpa using hx
    rw [(hcalc x hx').deriv]
    exact hsign x hx'

noncomputable def dvTmpZ (x : ℝ) : ℝ := Real.sqrt (1 - Real.exp (-2*x))
noncomputable def dvTmpF (x : ℝ) : ℝ := -Real.log ((1 + dvTmpZ x)/2)
noncomputable def dvTmpD (x : ℝ) : ℝ := -(1-dvTmpZ x)/dvTmpZ x
noncomputable def dvTmpA (z : ℝ) : ℝ := -Real.log (1-z^2)/(2*z)
noncomputable def dvTmpB (z : ℝ) : ℝ := (1-z)/Real.log (2/(1+z))

theorem dvTmpZ_props (x : ℝ) (hx : 0 < x) : 0 < dvTmpZ x ∧ dvTmpZ x < 1 := by
  have he : Real.exp (-2*x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hp : 0 < 1-Real.exp (-2*x) := by linarith
  have he0 := Real.exp_pos (-2*x)
  constructor
  · exact Real.sqrt_pos.2 hp
  · rw [dvTmpZ]
    calc
      Real.sqrt (1-Real.exp (-2*x)) < Real.sqrt 1 := Real.sqrt_lt_sqrt hp.le (by linarith)
      _ = 1 := Real.sqrt_one

theorem dvTmpZ_strict : StrictMonoOn dvTmpZ (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hn : -2*y < -2*x := by linarith
  have he : Real.exp (-2*y) < Real.exp (-2*x) := Real.exp_lt_exp.mpr hn
  have hx0 : 0 ≤ 1-Real.exp (-2*x) := by
    have := Real.exp_lt_one_iff.mpr (show -2*x < 0 by linarith)
    linarith
  exact Real.sqrt_lt_sqrt hx0 (by linarith)

theorem dvTmpF_log (x : ℝ) (hx : 0 < x) : dvTmpF x = Real.log (2/(1+dvTmpZ x)) := by
  have hz := dvTmpZ_props x hx
  have hid : 2/(1+dvTmpZ x) = ((1+dvTmpZ x)/2)⁻¹ := by field_simp
  rw [hid, Real.log_inv]
  rfl

theorem dvTmpF_pos (x : ℝ) (hx : 0 < x) : 0 < dvTmpF x := by
  rw [dvTmpF_log x hx]
  have hz := dvTmpZ_props x hx
  apply Real.log_pos
  apply (one_lt_div (by linarith : 0 < 1+dvTmpZ x)).2
  linarith

theorem dvTmp_elast_factor (x : ℝ) (hx : 0 < x) :
    -x*dvTmpD x/dvTmpF x = dvTmpA (dvTmpZ x)*dvTmpB (dvTmpZ x) := by
  have hz := dvTmpZ_props x hx
  have hzsq : (dvTmpZ x)^2 = 1-Real.exp (-2*x) := Real.sq_sqrt (by
    have := Real.exp_lt_one_iff.mpr (show -2*x < 0 by linarith)
    linarith)
  have hlog : Real.log (1-(dvTmpZ x)^2) = -2*x := by rw [hzsq]; simp
  have hf := dvTmpF_pos x hx
  have hf' : 0 < Real.log (2/(1+dvTmpZ x)) := by simpa [dvTmpF_log x hx] using hf
  rw [dvTmpF_log x hx]
  dsimp only [dvTmpD, dvTmpA, dvTmpB]
  rw [hlog]
  field_simp

theorem dvTmpA_pos (z : ℝ) (hz : z ∈ Ioo 0 1) : 0 < dvTmpA z := by
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  have hp : 0 < 1-z^2 := by nlinarith [mul_pos (show 0 < 1-z by linarith) (show 0 < 1+z by linarith)]
  have hh : 1-z^2 < 1 := by nlinarith
  have hl : Real.log (1-z^2) < 0 := Real.log_neg hp hh
  exact div_pos (by linarith) (by linarith)

theorem dvTmpB_pos (z : ℝ) (hz : z ∈ Ioo 0 1) : 0 < dvTmpB z := by
  have hp : 0 < 1+z := by linarith [hz.1]
  have hh : 1 < 2/(1+z) := (one_lt_div hp).2 (by linarith [hz.2])
  exact div_pos (by linarith [hz.2]) (Real.log_pos hh)

theorem dvTmp_elasticity_strict
    (hA : StrictMonoOn dvTmpA (Ioo 0 1))
    (hB : StrictMonoOn dvTmpB (Ioo 0 1)) :
    StrictMonoOn (fun x => -x * dvTmpD x / dvTmpF x) (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  change -x*dvTmpD x/dvTmpF x < -y*dvTmpD y/dvTmpF y
  rw [dvTmp_elast_factor x hx, dvTmp_elast_factor y hy]
  have hzx := dvTmpZ_props x hx
  have hzy := dvTmpZ_props y hy
  have hzxy : dvTmpZ x < dvTmpZ y := dvTmpZ_strict hx hy hxy
  exact mul_lt_mul (hA hzx hzy hzxy) (hB hzx hzy hzxy).le (dvTmpB_pos _ hzx) (dvTmpA_pos _ hzy).le

theorem dvTmp_ratio_conditional
    (hA : StrictMonoOn dvTmpA (Ioo 0 1))
    (hB : StrictMonoOn dvTmpB (Ioo 0 1))
    (hD : ∀ x, 0 < x → HasDerivAt dvTmpF (dvTmpD x) x)
    (s x y : ℝ) (hs : 1 < s) (hx : 0 < x) (hxy : x < y) :
    dvTmpF (s*y)/dvTmpF y < dvTmpF (s*x)/dvTmpF x := by
  exact strict_anti_scaled_ratio_of_elasticity dvTmpF dvTmpD dvTmpF_pos hD
    (dvTmp_elasticity_strict hA hB) s hs hx (lt_trans hx hxy) hxy

theorem dvTmpB_deriv (z : ℝ) (hz : z ∈ Ioo 0 1) :
    HasDerivAt dvTmpB (((1-z)/(1+z)-Real.log (2/(1+z)))/(Real.log (2/(1+z)))^2) z := by
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  have hp : 0 < 1+z := by linarith
  have hqpos : 0 < 2/(1+z) := div_pos (by norm_num) hp
  have hone : 1 < 2/(1+z) := (one_lt_div hp).2 (by linarith)
  have hlpos : 0 < Real.log (2/(1+z)) := Real.log_pos hone
  have hden : HasDerivAt (fun t : ℝ => 1+t) 1 z := by
    simpa using (hasDerivAt_id' z).const_add (1:ℝ)
  have hq : HasDerivAt (fun t : ℝ => 2/(1+t)) (-2/(1+z)^2) z := by
    have h := (hasDerivAt_const z (2:ℝ)).div hden (ne_of_gt hp)
    have heq : (0*(1+z)-2*1)/(1+z)^2 = -2/(1+z)^2 := by ring
    rw [heq] at h
    exact h
  have hlog : HasDerivAt (fun t : ℝ => Real.log (2/(1+t))) (-1/(1+z)) z := by
    have h := hq.log (ne_of_gt hqpos)
    have heq : (-2/(1+z)^2)/(2/(1+z)) = -1/(1+z) := by field_simp <;> try ring
    rw [heq] at h
    exact h
  have hnum : HasDerivAt (fun t : ℝ => 1-t) (-1) z := by
    simpa using (hasDerivAt_id' z).const_sub (1:ℝ)
  have h := hnum.div hlog (ne_of_gt hlpos)
  have heq : ((-1)*Real.log (2/(1+z))-(1-z)*(-1/(1+z)))/(Real.log (2/(1+z)))^2 =
      ((1-z)/(1+z)-Real.log (2/(1+z)))/(Real.log (2/(1+z)))^2 := by ring
  rw [heq] at h
  exact h

theorem dvTmpB_mono : StrictMonoOn dvTmpB (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro z hz
    exact (dvTmpB_deriv z hz).continuousAt.continuousWithinAt
  · intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := by simpa using hz
    rw [(dvTmpB_deriv z hz').deriv]
    have hp : 0 < 1+z := by linarith [hz'.1]
    have hone : 1 < 2/(1+z) := (one_lt_div hp).2 (by linarith [hz'.2])
    have hlog := Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hone) (ne_of_gt hone)
    have hid : 2/(1+z)-1 = (1-z)/(1+z) := by field_simp <;> try ring
    rw [hid] at hlog
    exact div_pos (by linarith) (sq_pos_of_pos (Real.log_pos hone))

theorem dvTmpA_deriv (z : ℝ) (hz : z ∈ Ioo 0 1) :
    HasDerivAt dvTmpA (((2*z/(1-z^2))*(2*z)+2*Real.log (1-z^2))/(2*z)^2) z := by
  have hz0 : 0 < z := hz.1
  have hz1 : z < 1 := hz.2
  have hp : 0 < 1-z^2 := by nlinarith [mul_pos (show 0 < 1-z by linarith) (show 0 < 1+z by linarith)]
  have harg : HasDerivAt (fun t : ℝ => 1-t^2) (-2*z) z := by
    have h := ((hasDerivAt_id' z).pow 2).const_sub (1:ℝ)
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, Pi.pow_apply, id_eq, neg_mul] using h
  have hlog := harg.log (ne_of_gt hp)
  have hnum := hlog.neg
  have hden : HasDerivAt (fun t : ℝ => 2*t) 2 z := by
    simpa using (hasDerivAt_id' z).const_mul (2:ℝ)
  have h := hnum.div hden (by linarith : 2*z ≠ 0)
  change HasDerivAt (fun t : ℝ => -Real.log (1-t^2)/(2*t))
    ((-((-2*z)/(1-z^2))*(2*z)-(-Real.log (1-z^2))*2)/(2*z)^2) z at h
  have heq : ((-((-2*z)/(1-z^2)))*(2*z)-(-Real.log (1-z^2))*2)/(2*z)^2 =
      ((2*z/(1-z^2))*(2*z)+2*Real.log (1-z^2))/(2*z)^2 := by ring
  rw [heq] at h
  exact h

theorem dvTmpA_mono : StrictMonoOn dvTmpA (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro z hz
    exact (dvTmpA_deriv z hz).continuousAt.continuousWithinAt
  · intro z hz
    have hz' : z ∈ Ioo (0:ℝ) 1 := by simpa using hz
    rw [(dvTmpA_deriv z hz').deriv]
    have hz0 : 0 < z := hz'.1
    have hz1 : z < 1 := hz'.2
    have hp : 0 < 1-z^2 := by nlinarith [mul_pos (show 0 < 1-z by linarith) (show 0 < 1+z by linarith)]
    have hbase : 0 < z^2/(1-z^2) := div_pos (sq_pos_of_pos hz0) hp
    have hbound := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv] at hbound
    have hid : (1-z^2)⁻¹ - 1 = z^2/(1-z^2) := by field_simp <;> try ring
    rw [hid] at hbound
    have hid2 : (2*z/(1-z^2))*(2*z) = 4*(z^2/(1-z^2)) := by ring
    rw [hid2]
    exact div_pos (by linarith) (sq_pos_of_pos (by linarith))

theorem dvTmpF_deriv (x : ℝ) (hx : 0 < x) : HasDerivAt dvTmpF (dvTmpD x) x := by
  have hz := dvTmpZ_props x hx
  have he : Real.exp (-2*x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrad : 0 < 1-Real.exp (-2*x) := by linarith
  have hzsq : dvTmpZ x ^ 2 = 1-Real.exp (-2*x) := Real.sq_sqrt hrad.le
  have hlin : HasDerivAt (fun t : ℝ => -2*t) (-2) x := by
    simpa using (hasDerivAt_id' x).const_mul (-2:ℝ)
  have hexp := (Real.hasDerivAt_exp (-2*x)).comp x hlin
  have harg := hexp.const_sub (1:ℝ)
  have hsqrt := harg.sqrt (ne_of_gt hrad)
  have hsqrt' : HasDerivAt dvTmpZ (Real.exp (-2*x)/dvTmpZ x) x := by
    change HasDerivAt dvTmpZ (-(Real.exp (-2*x)*(-2))/(2*dvTmpZ x)) x at hsqrt
    have heq : - (Real.exp (-2*x)*(-2))/(2*dvTmpZ x) = Real.exp (-2*x)/dvTmpZ x := by ring
    rw [heq] at hsqrt
    exact hsqrt
  have hplus := hsqrt'.const_add (1:ℝ)
  have havg := hplus.div_const (2:ℝ)
  have havgpos : 0 < (1+dvTmpZ x)/2 := by linarith [hz.1]
  have hlog := havg.log (ne_of_gt havgpos)
  have hfinal := hlog.neg
  have heq : -(Real.exp (-2*x)/dvTmpZ x/2/((1+dvTmpZ x)/2)) = dvTmpD x := by
    dsimp only [dvTmpD]
    have hnz : dvTmpZ x ≠ 0 := ne_of_gt hz.1
    have hp : 1+dvTmpZ x ≠ 0 := by linarith [hz.1]
    field_simp
    simp only [neg_mul] at *
    nlinarith [hzsq]
  rw [heq] at hfinal
  exact hfinal

theorem dvTmp_ratio_final (s x y : ℝ) (hs : 1 < s) (hx : 0 < x) (hxy : x < y) :
    dvTmpF (s*y)/dvTmpF y < dvTmpF (s*x)/dvTmpF x := by
  exact dvTmp_ratio_conditional dvTmpA_mono dvTmpB_mono dvTmpF_deriv s x y hs hx hxy

end DvSpSchmidtLossWork

theorem dv_sp_schmidt_loss_power_ratio_strict (s x y : ℝ) (hs : 1 < s) (hx : 0 < x) (hxy : x < y) : let f : ℝ → ℝ := fun t => -Real.log ((1+Real.sqrt (1-Real.exp (-2*t)))/2); f (s*y)/f y < f (s*x)/f x := by
  exact DvSpSchmidtLossWork.dvTmp_ratio_final s x y hs hx hxy
