import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Tcs.F

/-!
# coloring_profile_factor_tangent

Topic: information   Node: 58b82f21e87a

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For integer t≥4 write H=51/50. For 0≤k with kH<1 assume 2kt≤t−1 and (1−H/t)^t+H(1−H/t)^(t−1)/(1−kH)≤1. For 0≤M≤H and M≤m≤t, the tangent line at m to (1+k(x−M))(1−x/t)^t lies below its graph throughout [0,t].
-/

namespace ColoringFactor

open Set

lemma rise {f d : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hs : ∀ x ∈ Icc a b, 0 ≤ d x) : f a ≤ f b := by
  have hm : MonotoneOn f (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hs x (interior_subset hx)
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma fall {f d : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (d x) x)
    (hs : ∀ x ∈ Icc a b, d x ≤ 0) : f b ≤ f a := by
  exact neg_le_neg_iff.mp (rise (f := fun x => -f x) (d := fun x => -d x) h
    (fun x hx => (hd x hx).neg) (fun x hx => neg_nonneg.mpr (hs _ hx)))

noncomputable def test (t k x : ℝ) :=
  t-1-2*k*t+k*(3-t+k*t)*x-k^2*x^2

lemma earlier {t k x y : ℝ} (h : 2*k*t ≤ t-1)
    (hy : 0 ≤ y) (hle : y ≤ x) (hx : 0 ≤ test t k x) :
    0 ≤ test t k y := by
  rcases (hy.trans hle).eq_or_lt with he|he
  · have he' : y = 0 := by linarith
    rw [he']
    unfold test
    linarith
  apply nonneg_of_mul_nonneg_right _ he
  unfold test at *
  linarith only [mul_nonneg hy hx, mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hle),
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg k) hy) he.le) (sub_nonneg.mpr hle)]

noncomputable def ratio (n : ℕ) (k x : ℝ) :=
  let t : ℝ := n+2
  (1-x/t)^(n+2) + x*(1-x/t)^(n+1)/(1-k*x)

lemma ratio_diff (n : ℕ) (k x : ℝ) (h : 0 < 1-k*x) :
    let t : ℝ := n+2
    HasDerivAt (ratio n k)
      (-(x*(1-x/t)^n)*test t k x/(t*(1-k*x)^2)) x := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have d := hasDerivAt_id' x
  have hu := (d.div_const t).const_sub 1
  have hd := (d.const_mul k).const_sub 1
  have hr := (hu.pow (n+2)).add ((d.mul (hu.pow (n+1))).div hd h.ne')
  change HasDerivAt (fun y => (1-y/t)^(n+2)+y*(1-y/t)^(n+1)/(1-k*y)) _ _
  convert! hr using 1
  simp only [Pi.pow_apply,Pi.mul_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    show n+2-1=n+1 by omega,pow_succ _ n]
  unfold test t
  generalize hP : 1-k*x = P
  have hP0 : 0 < P := hP ▸ h
  field_simp
  rw [← hP]
  ring

lemma ratio_le (n : ℕ) {k x : ℝ} (hk : 0 ≤ k) (hk' : k*(51/50) < 1)
    (ht : 2*k*((n : ℝ)+2) ≤ (n : ℝ)+2-1) (h1 : ratio n k (51/50) ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 51/50) : ratio n k x ≤ 1 := by
  let t : ℝ := n+2
  have ht' : 51/50 ≤ t := by unfold t; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd (y : ℝ) (hy : y ≤ 51/50) : 0 < 1-k*y :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hy hk).trans_lt hk')
  have hu (y : ℝ) (hy : y ≤ 51/50) : 0 ≤ 1-y/t :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr (hy.trans ht'))
  by_cases hh : 0 ≤ test t k x
  · have h0 : ratio n k 0 = 1 := by simp [ratio]
    refine le_trans (fall (d := fun y => -(y*(1-y/t)^n)*test t k y/(t*(1-k*y)^2)) hx
      (fun y hy => ratio_diff n _ _ (hd y (hy.2.trans hx'))) ?_) h0.le
    intro y hy
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hy.1
        (pow_nonneg (hu _ (hy.2.trans hx')) _))) (earlier ht hy.1 hy.2 hh))
      (mul_nonneg (by linarith) (sq_nonneg _))
  refine le_trans (rise (d := fun y => -(y*(1-y/t)^n)*test t k y/(t*(1-k*y)^2)) hx'
    (fun y hy => ratio_diff n _ _ (hd y hy.2)) ?_) h1
  intro y hy
  have hne : test t k y ≤ 0 := le_of_not_ge fun h => hh (earlier ht hx hy.1 h)
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr
    (mul_nonneg (hx.trans hy.1) (pow_nonneg (hu _ hy.2) _))) hne)
    (mul_nonneg (by linarith) (sq_nonneg _))

lemma supports {f d e g : ℝ → ℝ} {M m y t : ℝ}
    (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, HasDerivAt d (e x) x)
    (hsgn : ∀ x ∈ Icc (0 : ℝ) t, 0 ≤ g x → 0 ≤ e x)
    (hneg : ∀ x ∈ Icc (0 : ℝ) t, g x ≤ 0 → e x ≤ 0)
    (hg : Monotone g) (hgM : 0 ≤ g M)
    (hM : 0 ≤ M) (hm : M ≤ m) (hmt : m ≤ t)
    (hy : 0 ≤ y) (hyt : y ≤ t)
    (hz : f M-M*d M ≤ f 0) : f m + d m*(y-m) ≤ f y := by
  have hm0 := hM.trans hm
  have h1 (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ t) (hab : a ≤ b) (h : 0 ≤ g a) :
      d a ≤ d b :=
    rise hab (fun u _ => he u) (fun u hu => hsgn u ⟨ha.trans hu.1,hu.2.trans hb⟩ (h.trans (hg hu.1)))
  have h2 (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ t) (hab : a ≤ b) (h : g b ≤ 0) :
      d b ≤ d a :=
    fall hab (fun u _ => he u) (fun u hu => hneg u ⟨ha.trans hu.1,hu.2.trans hb⟩ ((hg hu.2).trans h))
  let F (x : ℝ) := f x-d m*x
  have hF (x) : HasDerivAt F (d x-d m) x := by
    unfold F
    convert! (hd x).sub ((hasDerivAt_id' x).const_mul (d m)) using 1
    simp
  have hgm := hgM.trans (hg hm)
  have hmz : F m ≤ F 0 := by
    have h3 : F m ≤ F M := fall hm (fun x _ => hF x) (fun x hx =>
      sub_nonpos.mpr (h1 x m (hM.trans hx.1) hmt hx.2 (hgM.trans (hg hx.1))))
    unfold F at h3 ⊢
    linarith only [h3,hz,mul_le_mul_of_nonneg_left (h1 M m hM hmt hm hgM) hM]
  suffices F m ≤ F y by unfold F at this; linarith only [this]
  rcases le_total m y with h|h
  · exact rise h (fun x _ => hF x) (fun x hx => sub_nonneg.mpr (h1 m x hm0 (hx.2.trans hyt) hx.1 hgm))
  by_cases hbad : g y ≤ 0 ∧ d m ≤ d y
  · exact hmz.trans (rise hy (fun x _ => hF x) fun x hx =>
      sub_nonneg.mpr (hbad.2.trans (h2 x y hx.1 hyt hx.2 hbad.1)))
  refine fall h (fun x _ => hF x) ?_
  intro x hx
  apply sub_nonpos.mpr
  rcases le_total 0 (g x) with hp|hp
  · exact h1 x m (hy.trans hx.1) hmt hx.2 hp
  have hdy : d y ≤ d m := le_of_not_ge fun h' => hbad ⟨(hg hx.1).trans hp,h'⟩
  exact (h2 y x hy (hx.2.trans hmt) hx.1 hp).trans hdy

end ColoringFactor

theorem coloring_profile_factor_tangent {t : ℕ} (ht : 4 ≤ t)
    {k M m y : ℝ} (hk : 0 ≤ k) (hk1 : k*(51/50) < 1)
    (hk2 : 2*k*t ≤ (t : ℝ)-1)
    (hend : (1-(51/50)/(t : ℝ))^t + (51/50)*(1-(51/50)/(t : ℝ))^(t-1)/(1-k*(51/50)) ≤ 1)
    (hM : 0 ≤ M) (hM' : M ≤ 51/50) (hm : M ≤ m) (hmt : m ≤ t)
    (hy : 0 ≤ y) (hyt : y ≤ t) :
    let f (x : ℝ) := (1+k*(x-M))*(1-x/t)^t
    let d := (1-m/t)^(t-1)*(k*(1-m/t)-(1+k*(m-M)))
    f m + d*(y-m) ≤ f y := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = n+2 := ⟨t-2,by omega⟩
  simp only [Nat.cast_add,Nat.cast_ofNat,show n+2-1=n+1 by omega] at *
  let T : ℝ := n+2
  let f (x : ℝ) := (1+k*(x-M))*(1-x/T)^(n+2)
  have ht0 : 0 < T := by unfold T; positivity
  let D (x : ℝ) := (1-x/T)^(n+1)*(k*(1-x/T)-(1+k*(x-M)))
  let G (x : ℝ) := (T-1)*(1+k*(x-M))-2*k*(T-x)
  let E (x : ℝ) := (1-x/T)^n/T*G x
  have hder (x : ℝ) : HasDerivAt f (D x) x := by
    have hi := hasDerivAt_id' x
    have hu := (hi.div_const T).const_sub 1
    have hv := ((hi.sub_const M).const_mul k).const_add 1
    change HasDerivAt (fun u => (1+k*(u-M))*(1-u/T)^(n+2)) _ _
    convert! hv.mul (hu.pow (n+2)) using 1
    simp only [Pi.pow_apply,show n+2-1=n+1 by omega,Nat.cast_add,Nat.cast_ofNat]
    unfold D T
    rw [pow_succ _ (n+1)]
    field_simp
    ring
  have hder' (x : ℝ) : HasDerivAt D (E x) x := by
    have hi := hasDerivAt_id' x
    have hu := (hi.div_const T).const_sub 1
    have hv := ((hi.sub_const M).const_mul k).const_add 1
    unfold D
    convert! (hu.pow (n+1)).mul ((hu.const_mul k).sub hv) using 1
    simp only [Pi.pow_apply,Pi.sub_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    unfold E G T
    rw [pow_succ _ n]
    field_simp
    ring
  have hgp : 0 ≤ G M := by unfold G T; linarith only [hk2,mul_nonneg hk hM]
  have hmono : Monotone G := by
    intro x y h
    unfold G
    linarith only [mul_nonneg (mul_nonneg ht0.le hk) (sub_nonneg.mpr h),
      mul_nonneg hk (sub_nonneg.mpr h)]
  have he (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) T) : 0 ≤ (1-x/T)^n/T :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one ht0).mpr hx.2)) _) ht0.le
  refine ColoringFactor.supports hder hder' (g := G)
    (fun x hx h => mul_nonneg (he x hx) h)
    (fun x hx h => mul_nonpos_of_nonneg_of_nonpos (he x hx) h)
    hmono hgp hM hm hmt hy hyt ?_
  have hh : ColoringFactor.ratio n k (51/50) ≤ 1 := by simpa [ColoringFactor.ratio] using hend
  have hrat := ColoringFactor.ratio_le n hk hk1 hk2 hh hM hM'
  have hmk : 0 < 1-k*M := sub_pos.mpr ((mul_le_mul_of_nonneg_left hM' hk).trans_lt hk1)
  change (1-M/T)^(n+2)+M*(1-M/T)^(n+1)/(1-k*M) ≤ 1 at hrat
  rw [← le_sub_iff_add_le',div_le_iff₀ hmk] at hrat
  change (1+k*(M-M))*(1-M/T)^(n+2) - M*D M ≤ (1+k*(0-M))*(1-0/T)^(n+2)
  unfold D
  rw [zero_div,sub_zero,one_pow,pow_succ _ (n+1)]
  rw [pow_succ _ (n+1)] at hrat
  linarith only [hrat]
