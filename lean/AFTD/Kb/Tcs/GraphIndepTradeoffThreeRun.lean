import AFTD.Prelude
import AFTD.Kb.Tcs.GraphIndepTradeoffSecant
import AFTD.Kb.Tcs.ColoringProfilePairCharge
import AFTD.Kb.Tcs.ColoringProfileHarmonicCharge
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# graph_indep_tradeoff_three_run

Topic: graphs   Node: 51cb33f3da02

Provenance: helper lemma. Step toward graph_indep_complement_growth_tradeoff (OP-4254), motivated by arXiv:1808.03932, §8.2 and final Problem 13.7.

For positive X,Y and nonnegative real lengths p,q,r, apply a universal, an isolated and a universal run to (X,Y). A universal run of length t subtracts t in the first coordinate and multiplies the second by exp(−t/Y), and an isolated run interchanges the roles with exp(−t/X). Two runs of the same total duration in one order or the other give exactly the same first output and at most the second output, regardless of their signs.
-/

namespace TradeCalc
open Real Set
noncomputable section

def N (x C u : ℝ) := C - u - x * exp (-(u / x))
def D (x u : ℝ) := 1 - exp (-(u / x))
def P (x C u : ℝ) := N x C u / D x u
def B (x y C T u : ℝ) :=
  (y * exp (-(P x C u / y)) - u) * exp (-((T - u - P x C u) / y))
def F (x y C T u : ℝ) :=
  (P x C u / y * (u / x / (exp (u / x) - 1) - ColoringHarmonic.phi (P x C u / y))) *
    exp (-((T - u - P x C u) / y))

variable {x y C T u v : ℝ}

lemma dpos (hx : 0 < x) (hu : 0 < u) : 0 < D x u :=
  sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hu hx)))

lemma dN (hx : 0 < x) (C u : ℝ) : HasDerivAt (N x C) (-D x u) u := by
  have h := hasDerivAt_id' u
  convert! (h.const_sub C).sub (((h.div_const x).neg.exp).const_mul x) using 1
  unfold D
  simp only [Pi.neg_apply]
  field_simp
  ring

lemma ndec (hx : 0 < x) (hu : 0 < u) (huv : u < v) :
    N x C v < N x C u := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (N x C) (fun t => -D x t)
    huv (fun t _ => (dN hx C t).continuousAt.continuousWithinAt) (fun t _ => dN hx C t)
  have h : (N x C v - N x C u) / (v-u) < 0 := by
    rw [← he]; exact neg_neg_of_pos (dpos hx (hu.trans hc.1))
  rw [div_lt_iff₀ (sub_pos.mpr huv), zero_mul] at h
  exact sub_neg.mp h

lemma pdec (hx : 0 < x) (hu : 0 < u) (huv : u < v) (hv : 0 ≤ N x C v) :
    P x C v ≤ P x C u := by
  have hD : D x u ≤ D x v :=
    sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right huv.le hx.le))) _
  exact div_le_div₀ (hv.trans (ndec hx hu huv).le) (ndec hx hu huv).le (dpos hx hu) hD

lemma dP (hx : 0 < x) (C : ℝ) (hu : 0 < u) :
    HasDerivAt (P x C) (-1 - P x C u / (x * (exp (u / x) - 1))) u := by
  have he : 0 < exp (u / x) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (div_pos hu hx))
  have hd : HasDerivAt (D x) (exp (-(u / x)) / x) u := by
    convert! (((hasDerivAt_id' u).div_const x).neg.exp.const_sub (1:ℝ)) using 1
    simp only [Pi.neg_apply]
    ring
  convert! (dN hx C u).div hd (dpos hx hu).ne' using 1
  unfold P
  have hd' := dpos hx hu
  have hrel : D x u = exp (-(u / x)) * (exp (u / x) - 1) := by
    rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]; rfl
  field_simp
  rw [hrel]
  ring

lemma dB (hx : 0 < x) (hy : 0 < y) (T : ℝ) (hu : 0 < u) (hp : 0 < P x C u) :
    HasDerivAt (B x y C T) (F x y C T u) u := by
  have h := dP hx C hu
  have ht := hasDerivAt_id' u
  have h₁ := (((h.div_const y).neg.exp.const_mul y).sub ht)
  have h₂ := ((((ht.const_sub T).sub h).div_const y).neg.exp)
  convert! h₁.mul h₂ using 1
  unfold F
  simp only [Pi.neg_apply,Pi.sub_apply]
  rw [ColoringHarmonic.phi, if_neg (div_pos hp hy).not_ge, mul_sub,
      mul_div_cancel₀ _ (div_pos hp hy).ne']
  have he : 0 < exp (u / x) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (div_pos hu hx))
  field_simp
  ring

lemma endpoints
    (sec : ∀ {a b : ℝ}, 0 < a → a ≤ b → b / (exp b - 1) ≤ a / (exp a - 1))
    (hx : 0 < x) (hy : 0 < y) {l q h : ℝ} (hl : 0 < l)
    (hlq : l < q) (hqh : q < h) (hh : N x C h = 0) (T : ℝ) :
    B x y C T l ≤ B x y C T q ∨ B x y C T h ≤ B x y C T q := by
  have hp (t : ℝ) (ht : t ∈ Ioo l h) : 0 < P x C t := by
    have ht0 := hl.trans ht.1
    exact div_pos (show 0 < N x C t by rw [← hh]; exact ndec hx ht0 ht.2) (dpos hx ht0)
  have hc : ContinuousOn (B x y C T) (Icc l h) := by
    intro t ht
    have ht0 := hl.trans_le ht.1
    have hpt := (dP hx C ht0).continuousAt
    have hy0 : ContinuousAt (fun _ : ℝ => y) t := continuousAt_const
    have hT0 : ContinuousAt (fun _ : ℝ => T) t := continuousAt_const
    exact (((hy0.mul ((hpt.div_const y).neg.rexp)).sub (continuousAt_id' t)).mul
      ((((hT0.sub (continuousAt_id' t)).sub hpt).div_const y).neg.rexp)).continuousWithinAt
  have hd (t) (ht : t ∈ Ioo l h) := dB hx hy T (hl.trans ht.1) (hp t ht)
  by_contra! he
  obtain ⟨c,hc',ec⟩ := exists_hasDerivAt_eq_slope _ (F x y C T) hlq
    (hc.mono (Icc_subset_Icc le_rfl hqh.le)) (fun t ht => hd t ⟨ht.1,ht.2.trans hqh⟩)
  obtain ⟨d,hd',ed⟩ := exists_hasDerivAt_eq_slope _ (F x y C T) hqh
    (hc.mono (Icc_subset_Icc hlq.le le_rfl)) (fun t ht => hd t ⟨hlq.trans ht.1,ht.2⟩)
  have hpc := hp c ⟨hc'.1,hc'.2.trans hqh⟩
  have hpd := hp d ⟨hlq.trans hd'.1,hd'.2⟩
  have hc0 := hl.trans hc'.1
  have hd0 := (hl.trans hlq).trans hd'.1
  have hcd := hc'.2.trans hd'.1
  have hcneg : F x y C T c < 0 := by
    rw [ec]; exact div_neg_of_neg_of_pos
      (sub_neg.mpr he.1) (sub_pos.mpr hlq)
  have hdpos : 0 < F x y C T d := by rw [ed]; exact div_pos (sub_pos.mpr he.2) (sub_pos.mpr hqh)
  have hsec := sec (div_pos hc0 hx) (div_le_div_of_nonneg_right hcd.le hx.le)
  have hphi := ColoringPairs.anti (div_le_div_of_nonneg_right
    (pdec hx hc0 hcd (show 0 ≤ N x C d by rw [← hh]; exact (ndec hx hd0 hd'.2).le)) hy.le)
  unfold F at hcneg hdpos
  have hlt := pos_of_mul_pos_right (pos_of_mul_pos_left hdpos (exp_pos _).le) (div_pos hpd hy).le
  have hle := le_trans hlt.le (sub_le_sub hsec hphi)
  exact hcneg.not_ge (mul_nonneg (mul_nonneg (div_pos hpc hy).le hle) (exp_pos _).le)

end
end TradeCalc

open TradeCalc in
theorem graph_indep_tradeoff_three_run {X Y p q r : ℝ}
    (hx : 0 < X) (hy : 0 < Y) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    let a := (X - p) * Real.exp (-(q / X)) - r
    let b := (Y * Real.exp (-(p / Y)) - q) * Real.exp (-(r / Y))
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = p + q + r ∧
      (((X - u) * Real.exp (-(v / X)) = a ∧ Y * Real.exp (-(u / Y)) - v ≤ b) ∨
       (X * Real.exp (-(u / X)) - v = a ∧ (Y - u) * Real.exp (-(v / Y)) ≤ b)) := by
  intro a b
  rcases hp.eq_or_lt with h|hp
  · subst p
    exact ⟨q,r,hq,hr,by ring,Or.inr (by simp [a,b])⟩
  rcases hq.eq_or_lt with h|hq
  · subst q
    refine ⟨p+r,0,by positivity,le_rfl,by ring,Or.inl ?_⟩
    simp only [a,b,zero_div,neg_zero,Real.exp_zero,mul_one,sub_zero,add_div,neg_add,
      Real.exp_add,mul_assoc]
    constructor <;> linarith
  rcases hr.eq_or_lt with h|hr
  · subst r
    exact ⟨p,q,hp.le,hq.le,by ring,Or.inl (by simp [a,b])⟩
  let T := p + q + r
  let C := T + a
  let f := fun t : ℝ => (X - T + t) * Real.exp (-(t/X)) - a
  have hD := dpos hx hq
  have hNq : N X C q = p * D X q := by unfold N D C a T; ring
  have hfq : 0 < f q := by
    have h : f q = r * D X q := by unfold f D a T; ring
    rw [h]; exact mul_pos hr hD
  have h0 : f 0 < 0 := by
    have ht : X * D X q < q := by
      have e := Real.add_one_lt_exp (neg_ne_zero.mpr (div_pos hq hx).ne')
      have m := mul_lt_mul_of_pos_left e hx
      rw [mul_add, mul_neg, mul_div_cancel₀ _ hx.ne'] at m
      unfold D
      linarith only [m]
    simp only [f, zero_div, neg_zero, Real.exp_zero, mul_one, add_zero]
    unfold C at hNq
    unfold N at hNq
    unfold D at ht
    linarith only [ht,hNq,mul_pos hp hD]
  have hc : Continuous f := by unfold f; fun_prop
  obtain ⟨l,hl,hfl⟩ := intermediate_value_Icc hq.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f q) from ⟨h0.le,hfq.le⟩)
  have hl0 : 0 < l := lt_of_le_of_ne hl.1 (by rintro rfl; exact h0.ne hfl)
  have hlq : l < q := lt_of_le_of_ne hl.2 (by rintro rfl; exact hfq.ne' hfl)
  have hqT : q < T := by unfold T; linarith
  have hNT : N X C T < 0 := by
    have hT' : a < X * Real.exp (-(T / X)) := by
      have h1 := Real.add_one_le_exp (-((T-q)/X))
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(q / X))).le
      rw [← Real.exp_add,show -(q / X) + -((T-q)/X) = -(T / X) by ring] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hx.le
      rw [mul_left_comm, mul_add X, mul_neg, mul_div_cancel₀ _ hx.ne', mul_one] at h3
      have h4 := mul_pos hr hD
      unfold D at h4
      unfold T at h3 ⊢
      unfold a
      linarith only [h3,h4]
    unfold N C
    linarith only [hT']
  have hNpos : 0 < N X C q := by rw [hNq]; exact mul_pos hp hD
  have hcn : Continuous (N X C) := by unfold N; fun_prop
  obtain ⟨h,hh,hNh⟩ := intermediate_value_Icc' hqT.le hcn.continuousOn
    (show (0:ℝ) ∈ Set.Icc (N X C T) (N X C q) from ⟨hNT.le,hNpos.le⟩)
  have hqh : q < h := lt_of_le_of_ne hh.1 (by rintro rfl; exact hNpos.ne' hNh)
  have hpq : P X C q = p := by unfold P; rw [hNq,mul_div_cancel_right₀ _ hD.ne']
  have hb : B X Y C T q = b := by
    unfold B; rw [hpq,show T-q-p = r by unfold T; ring]
  rcases endpoints graph_indep_tradeoff_secant hx hy hl0 hlq hqh hNh T with hle|hle
  · have hpl : P X C l = T-l := by
      apply (div_eq_iff (dpos hx hl0).ne').mpr
      unfold N C D
      unfold f at hfl
      linarith only [hfl]
    refine ⟨T-l,l,sub_nonneg.mpr (hlq.trans hqT).le,hl0.le,sub_add_cancel ..,Or.inl ⟨?_,?_⟩⟩
    · rw [show X-(T-l) = X-T+l by ring]
      exact sub_eq_zero.mp hfl
    · rw [hb] at hle
      unfold B at hle
      simpa [hpl] using hle
  · have hph : P X C h = 0 := by unfold P; rw [hNh,zero_div]
    refine ⟨h,T-h,(hq.trans hqh).le,sub_nonneg.mpr hh.2,by unfold T; ring,Or.inr ⟨?_,?_⟩⟩
    · unfold N C at hNh
      linarith only [hNh]
    · rw [hb] at hle
      unfold B at hle
      simpa [hph] using hle
