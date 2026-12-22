import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorTangent
import AFTD.Kb.Tcs.F

/-!
# coloring_profile_knot_charge

Topic: information   Node: b675e1ead1a5

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For a grid of admissible row loads, a supporting line for their tilted inverse charges exists under the shifted power comparison at mass M.
-/

set_option maxHeartbeats 2000000
namespace ColoringKnot
open ColoringFactor
lemma ratio_bound (n : ℕ) {k x J : ℝ} (hJ : J ≤ (n:ℝ)+2) (hk : 0 ≤ k) (hk' : k*J < 1)
    (ht : 2*k*((n : ℝ)+2) ≤ (n : ℝ)+2-1) (h1 : ratio n k J ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ J) : ratio n k x ≤ 1 := by
  let t : ℝ := n+2
  have ht0 : 0 < t := by unfold t; positivity
  have ht' : J ≤ t := hJ
  have hd (y : ℝ) (hy : y ≤ J) : 0 < 1-k*y :=
    sub_pos.mpr ((mul_le_mul_of_nonneg_left hy hk).trans_lt hk')
  have hu (y : ℝ) (hy : y ≤ J) : 0 ≤ 1-y/t :=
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

def rates (t : ℕ) : Prop :=
  let u : ℚ := 697/1000
  let a : ℚ := 69/100
  let J := t*u/(t-a)
  let z := 1-J/t
  z^t+J*z^(t-1)/(1-221/500*u) ≤ 1 ∧ (1+a/t)^t ≤ 2

instance (t : ℕ) : Decidable (rates t) := by unfold rates; infer_instance

lemma rates_ok : ((List.range 256).all fun t => decide (t<4 ∨ rates t)) = true := by
  decide +kernel

lemma bounds {t : ℕ} (ht : 4 ≤ t) (ht' : t < 256) :
    let J := (t:ℝ)*(697/1000)/(t-69/100 : ℝ)
    (1-J/t)^t+J*(1-J/t)^(t-1)/(1-221/500*(697/1000)) ≤ 1 ∧
      (1+69/100/(t:ℝ))^t ≤ 2 := by
  have h := of_decide_eq_true (List.all_eq_true.mp rates_ok t (List.mem_range.mpr ht'))
  obtain ⟨a,b⟩ := h.resolve_left (not_lt.mpr ht)
  exact ⟨by simpa using (Rat.cast_le (K:=ℝ)).mpr a,by simpa using (Rat.cast_le (K:=ℝ)).mpr b⟩

end ColoringKnot
theorem coloring_profile_knot_ratio {t : ℕ} {k M : ℝ} (ht : 4 ≤ t) (ht' : t < 256)
    (hk : 0 ≤ k) (hk' : k ≤ 221/500) (hm : 1 ≤ M) (hm' : M ≤ 1387/1000) :
    (1-M/t)^t*(1+(t/(t-M)-k)*(M-69/100)) ≤
      (1+k*(69/100-M))*(1-69/100/(t:ℝ))^t := by
  have hb := (ColoringKnot.bounds ht ht').1
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t=n+2 := ⟨t-2,by omega⟩
  simp only [Nat.cast_add,Nat.cast_ofNat,show n+2-1=n+1 by omega] at *
  let T := (n:ℝ)+2
  have hT : 4 ≤ T := by unfold T; exact_mod_cast ht
  have ht0 : 0 < T := by linarith
  have ht1 : 0 < T-69/100 := by linarith
  have htclear : 0 < T*100 - 69 := by linarith
  have ht2 : 0 < T-M := by linarith
  let u := M-69/100
  let x := T*u/(T-69/100)
  let J := T*(697/1000)/(T-69/100)
  let K := k*(T-69/100)/T
  have hK : 0 ≤ K := by unfold K; positivity
  have hx0 : 0 ≤ x := div_nonneg (mul_nonneg ht0.le (by unfold u; linarith)) ht1.le
  have hx : x ≤ J := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by unfold u; linarith) ht0.le) ht1.le
  have hJ : J ≤ T := (div_le_iff₀ ht1).mpr
    (mul_le_mul_of_nonneg_left (by linarith) ht0.le)
  have hkJ : K*J=k*(697/1000) := by unfold K J; field_simp
  have hkx : K*x=k*u := by unfold K x; field_simp
  have htK : 2*K*T ≤ T-1 := by
    rw [mul_assoc]
    unfold K
    rw [div_mul_cancel₀ _ ht0.ne']
    linarith only [mul_le_mul_of_nonneg_right hk' ht1.le,hT]
  have hJ' : 0 ≤ 1-J/T := sub_nonneg.mpr ((div_le_one ht0).mpr hJ)
  have hr : ColoringFactor.ratio n K J ≤ 1 := by
    change (1-J/T)^(n+2)+J*(1-J/T)^(n+1)/(1-K*J) ≤ 1
    rw [hkJ]
    refine le_trans (add_le_add_right (div_le_div_of_nonneg_left ?_ ?_ ?_) _) hb
    · exact mul_nonneg (hx0.trans hx) (pow_nonneg hJ' _)
    · norm_num
    linarith
  have h := ColoringKnot.ratio_bound n hJ hK (by rw [hkJ]; linarith) htK hr hx0 hx
  change (1-x/T)^(n+2)+x*(1-x/T)^(n+1)/(1-K*x) ≤ 1 at h
  have hk0 : 0 < 1-k*u := by
    unfold u
    linarith only [mul_le_mul_of_nonneg_left hm' hk,hk',hk]
  have e : 1-x/T=(T-M)/(T-69/100) := by unfold x u; field_simp; ring
  rw [hkx,e,← le_sub_iff_add_le',div_le_iff₀ hk0] at h
  let v := (T-M)/(T-69/100)
  have hv : 0 < v := div_pos ht2 ht1
  have hx' : x=T/(T-M)*u*v := by unfold x v; field_simp
  have haux : v^(n+2)*(1+(T/(T-M)-k)*u) ≤ 1-k*u := by
    rw [hx'] at h
    change T/(T-M)*u*v*v^(n+1) ≤ (1-v^(n+2))*(1-k*u) at h
    rw [mul_assoc,← pow_succ'] at h
    linarith only [h]
  have hbase : 0 ≤ 1-69/100/T := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  have hrel : 1-M/T=(1-69/100/T)*v := by unfold v; field_simp
  change (1-M/T)^(n+2)*(1+(T/(T-M)-k)*u) ≤ (1+k*(69/100-M))*(1-69/100/T)^(n+2)
  rw [hrel,mul_pow,mul_assoc,mul_comm (1+k*_),
    show 1+k*(69/100-M)=1-k*u by unfold u; ring]
  exact mul_le_mul_of_nonneg_left haux (pow_nonneg hbase _)

set_option maxHeartbeats 3000000
namespace ColoringKnot

lemma quartic {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 69/100) :
    1+11/10*u ≤ (1-16/25*u)*(1+u/2)^4 := by
  have h5 : u^5 ≤ (69/100)*u^4 := by rw [pow_succ,mul_comm]; gcongr
  have h4 : u^4 ≤ (69/100)*u^3 := by rw [pow_succ,mul_comm]; gcongr
  have h3 : u^3 ≤ (69/100)*u^2 := by rw [pow_succ,mul_comm]; gcongr
  have h2 : u^2 ≤ (69/100)*u := by rw [sq,mul_comm]; gcongr
  linarith only [h5,h4,h3,h2,hu]

lemma quartic_power {t : ℕ} (ht : 4 ≤ t) {a y : ℝ}
    (ha : a ≤ 69/100) (hy : 0 ≤ y) (hy' : y ≤ a) (hb : (1+a/t)^t ≤ 2) :
    (1-a/t)^t*(1+(a-y)/2)^4*(1+y/t)^t ≤ 2*(1-y/t)^t := by
  have ht' : (4:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hm : 0 ≤ 1-a/t := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  have hm' : 0 ≤ 1-y/t := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  have hu := sub_nonneg.mpr hy'
  have hr := one_add_mul_self_le_rpow_one_add (s:=2*(a-y)/(t:ℝ)) (p:=(t:ℝ)/4)
    (by have : 0 ≤ 2*(a-y)/(t:ℝ) := by positivity
        linarith) (by linarith)
  rw [show (t:ℝ)/4*(2*(a-y)/t)=(a-y)/2 by field_simp; ring] at hr
  have hpow := pow_le_pow_left₀ (by positivity) hr 4
  rw [← Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
    Real.rpow_natCast] at hpow
  have hc : (1-a/t)*(1+2*(a-y)/t)*(1+y/t) ≤ (1+a/t)*(1-y/t) := by
    have h1 : 0 ≤ 2*(a-y)*((a-y)*t+a*y) := by have := hy.trans hy'; positivity
    field_simp
    linarith only [h1]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (pow_nonneg hm _))
    (show 0 ≤ (1+y/t)^t by positivity)).trans ?_
  rw [← mul_pow,← mul_pow]
  refine (pow_le_pow_left₀ (by positivity) hc t).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg hm' _)

end ColoringKnot

theorem coloring_profile_knot_double {t : ℕ} {k M y : ℝ} (ht : 4 ≤ t) (ht' : t < 256)
    (hk : 0 ≤ k) (hk' : k ≤ 221/500) (hm : 1 ≤ M) (hm' : M ≤ 1387/1000)
    (hy : 0 ≤ y) (hy' : y ≤ 69/100) :
    (1-M/t)^t*(1+(t/(t-M)-k)*(M-y))*(1+y/t)^t ≤
      2*((1+k*(y-M))*(1-y/t)^t) := by
  let a : ℝ := 69/100
  let u := a-y
  let D := 1+k*(a-M)
  let c := (t:ℝ)/(t-M)-k
  let E := 1+c*(M-a)
  have ht'1 : (4:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htm : 0 < (t:ℝ)-M := by linarith
  have hc : 0 ≤ c := sub_nonneg.mpr (hk'.trans ((le_div_iff₀ htm).mpr (by linarith)))
  have hc' : c ≤ 8/5 := by
    unfold c
    rw [sub_le_iff_le_add,div_le_iff₀ htm]
    linarith only [hm',ht'1,mul_nonneg hk htm.le]
  have hua : 0 ≤ M-a := by unfold a; linarith
  have hu : 0 ≤ u := sub_nonneg.mpr hy'
  have hu' : u ≤ 69/100 := sub_le_self a hy
  have hD : 0 ≤ D := by
    unfold D a
    linarith only [mul_le_mul_of_nonneg_left hm' hk,hk',hk]
  have hE : 0 ≤ E := by unfold E; positivity
  have hMq : 0 ≤ 1-M/t := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  have hb : 0 ≤ 1-a/t := sub_nonneg.mpr ((div_le_one ht0).mpr (by unfold a; linarith))
  have hb' : 0 ≤ 1-y/t := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  have hdc : k ≤ D*(16/25) := by
    unfold D a
    linarith only [mul_le_mul_of_nonneg_left hm' hk,hk']
  have hec : c ≤ E*(11/10) := by
    unfold E a
    linarith only [mul_le_mul_of_nonneg_left hm hc,hc',hc]
  have h1 : 1+c*(M-y) ≤ E*(1+11/10*u) := by
    have hu0 := mul_le_mul_of_nonneg_right hec hu
    unfold E u at *
    linarith only [hu0]
  have h2 : D*(1-16/25*u) ≤ 1+k*(y-M) := by
    have hu0 := mul_le_mul_of_nonneg_right hdc hu
    unfold D u at *
    linarith only [hu0]
  have h3 : (1-M/t)^t*E ≤ D*(1-a/t)^t :=
    coloring_profile_knot_ratio ht ht' hk hk' hm hm'
  have h4 := ColoringKnot.quartic_power ht (a:=a) le_rfl hy hy' (ColoringKnot.bounds ht ht').2
  have h5 := h1.trans (mul_le_mul_of_nonneg_left (ColoringKnot.quartic hu hu') hE)
  have hp : 0 ≤ 1-16/25*u := by linarith
  calc
    _ ≤ (1-M/t)^t*(E*((1-16/25*u)*(1+u/2)^4))*(1+y/t)^t := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5
        (pow_nonneg hMq _)) (by positivity)
    _ = ((1-M/t)^t*E)*((1-16/25*u)*(1+u/2)^4*(1+y/t)^t) := by ring
    _ ≤ D*(1-a/t)^t*((1-16/25*u)*(1+u/2)^4*(1+y/t)^t) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = D*(1-16/25*u)*((1-a/t)^t*(1+u/2)^4*(1+y/t)^t) := by ring
    _ ≤ D*(1-16/25*u)*(2*(1-y/t)^t) := mul_le_mul_of_nonneg_left h4 (by positivity)
    _ ≤ (1+k*(y-M))*(2*(1-y/t)^t) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 3000000
namespace ColoringKnot
open Set ColoringFactor
lemma supports_from {f d e g : ℝ → ℝ} {start M m y t : ℝ}
    (hd : ∀ x, HasDerivAt f (d x) x) (he : ∀ x, HasDerivAt d (e x) x)
    (hsgn : ∀ x ∈ Icc start t, 0 ≤ g x → 0 ≤ e x)
    (hneg : ∀ x ∈ Icc start t, g x ≤ 0 → e x ≤ 0)
    (hg : Monotone g) (hgM : 0 ≤ g M)
    (hM : start ≤ M) (hm : M ≤ m) (hmt : m ≤ t)
    (hy : start ≤ y) (hyt : y ≤ t)
    (hz : f M+(start-M)*d M ≤ f start) : f m + d m*(y-m) ≤ f y := by
  have hm0 := hM.trans hm
  have h1 (a b : ℝ) (ha : start ≤ a) (hb : b ≤ t) (hab : a ≤ b) (h : 0 ≤ g a) :
      d a ≤ d b :=
    rise hab (fun u _ => he u) (fun u hu => hsgn u ⟨ha.trans hu.1,hu.2.trans hb⟩ (h.trans (hg hu.1)))
  have h2 (a b : ℝ) (ha : start ≤ a) (hb : b ≤ t) (hab : a ≤ b) (h : g b ≤ 0) :
      d b ≤ d a :=
    fall hab (fun u _ => he u) (fun u hu => hneg u ⟨ha.trans hu.1,hu.2.trans hb⟩ ((hg hu.2).trans h))
  let F (x : ℝ) := f x-d m*x
  have hF (x) : HasDerivAt F (d x-d m) x := by
    unfold F
    convert! (hd x).sub ((hasDerivAt_id' x).const_mul (d m)) using 1
    simp
  have hgm := hgM.trans (hg hm)
  have hmz : F m ≤ F start := by
    have h3 : F m ≤ F M := fall hm (fun x _ => hF x) (fun x hx =>
      sub_nonpos.mpr (h1 x m (hM.trans hx.1) hmt hx.2 (hgM.trans (hg hx.1))))
    unfold F at h3 ⊢
    linarith only [h3,hz,mul_le_mul_of_nonneg_left (h1 M m hM hmt hm hgM) (sub_nonneg.mpr hM)]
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


end ColoringKnot

theorem coloring_profile_knot_line {t : ℕ} {k M m y : ℝ} (ht : 4 ≤ t) (ht' : t < 256)
    (hk : 0 ≤ k) (hk' : k ≤ 221/500) (hM : 1 ≤ M) (hM' : M ≤ 1387/1000)
    (hm : M ≤ m) (hmt : m ≤ t) (hy : 0 ≤ y) (hyt : y ≤ t) :
    let f (x : ℝ) := (1+k*(x-M))*(1-x/t)^t
    let d := (1-m/t)^(t-1)*(k*(1-m/t)-(1+k*(m-M)))
    (f m+d*(y-m) ≤ f y) ∨ (f m+d*(y-m))*(1+y/t)^t ≤ 2*f y := by
  have hl := coloring_profile_knot_ratio ht ht' hk hk' hM hM'
  have hh := coloring_profile_knot_double (y:=y) ht ht' hk hk' hM hM' hy
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, t = n+2 := ⟨t-2,by omega⟩
  simp only [Nat.cast_add,Nat.cast_ofNat,show n+2-1=n+1 by omega] at *
  let T : ℝ := n+2
  have hT : 4 ≤ T := by unfold T; exact_mod_cast ht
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
  have hgp : 0 ≤ G M := by unfold G; linarith only [hT,hM,mul_le_mul_of_nonneg_left hM hk,mul_le_mul_of_nonneg_left (show 0 ≤ T-1 by linarith) (by linarith : 0 ≤ 1-2*k)]
  have hmono : Monotone G := by
    intro x y h
    unfold G
    linarith only [mul_nonneg (mul_nonneg ht0.le hk) (sub_nonneg.mpr h),
      mul_nonneg hk (sub_nonneg.mpr h)]
  have he (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) T) : 0 ≤ (1-x/T)^n/T :=
    div_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one ht0).mpr hx.2)) _) ht0.le
  have htM : 0 < T-M := by linarith
  have form (x : ℝ) :
      f M+D M*(x-M) = (1-M/T)^(n+2)*(1+(T/(T-M)-k)*(M-x)) := by
    unfold f D
    rw [pow_succ _ (n+1)]
    field_simp
    ring
  have valid (x : ℝ) (hx : 69/100 ≤ x) (hx' : x ≤ T) : f m+D m*(x-m) ≤ f x := by
    apply ColoringKnot.supports_from hder hder' (g:=G) (M:=M)
      (fun u hu h => mul_nonneg (he u ⟨(by linarith : (0:ℝ) ≤ 69/100).trans hu.1,hu.2⟩) h)
      (fun u hu h => mul_nonpos_of_nonneg_of_nonpos (he u ⟨(by linarith : (0:ℝ) ≤ 69/100).trans hu.1,hu.2⟩) h)
      hmono hgp (by linarith) hm hmt hx hx'
    rw [mul_comm (_-M),form]
    exact hl
  change (f m+D m*(y-m) ≤ f y) ∨ (f m+D m*(y-m))*(1+y/T)^(n+2) ≤ 2*f y
  rcases le_total (69/100) y with h|h
  · exact Or.inl (valid y h hyt)
  have hd : D M ≤ D m := ColoringFactor.rise hm (fun x _ => hder' x) (fun x hx =>
    mul_nonneg (he x ⟨(by linarith : 0 ≤ M).trans hx.1,hx.2.trans hmt⟩)
      (hgp.trans (hmono hx.1)))
  have hlin : f m+D m*(y-m) ≤ f M+D M*(y-M) := by
    linarith only [valid M (by linarith) (hm.trans hmt),
      mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ M-y)]
  rw [form] at hlin
  exact Or.inr ((mul_le_mul_of_nonneg_right hlin (by positivity)).trans (hh h))

set_option maxHeartbeats 2600000
namespace ColoringKnot

lemma core {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hz : 0 < z) (hcz : c*z < 1)
    (hc : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t) (j : ℕ) :
    (j:ℝ)*z ≤ (1-(c:ℝ)*z+j*z)^t := by
  rcases lt_or_ge j c with h|h
  · rw [show 1-(c:ℝ)*z+j*z=1-((c:ℝ)-j)*z by ring]
    exact hc j h
  have hh : (c:ℝ)*z ≤ j*z := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hz.le
  have h1 : 1 ≤ 1-(c:ℝ)*z+j*z := by linarith
  exact le_trans (by linarith : (j:ℝ)*z ≤ 1-(c:ℝ)*z+j*z)
    (le_self_pow₀ h1 (show t ≠ 0 by omega))

lemma row {t : ℕ} {s x k M r u : ℝ} (ht : 4 ≤ t) (ht' : t < 256)
    (hs : 0 < s) (hx : 0 < x) (hk : 0 ≤ k) (hk' : k ≤ 221/500)
    (hm : M ≤ 1387/1000) (hr : r=(1-k*M)/t)
    (h1 : x ≤ (s+x)^t) (h2 : 2*x ≤ (s+2*x)^t)
    (h : let y := (t:ℝ)*(x/(s+x))
         let f := (1+k*(y-M))*(1-y/t)^t
         u ≤ f ∨ u*(1+y/t)^t ≤ 2*f) :
    u ≤ (r*x⁻¹+k*(s+x)⁻¹)*(t*s^t) := by
  let y := (t:ℝ)*(x/(s+x))
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hy : 0 ≤ y := by unfold y; positivity
  have he : 1-y/t=s/(s+x) := by unfold y; field_simp; ring
  have he' : 1+y/t=(s+2*x)/(s+x) := by unfold y; field_simp; ring
  have h0 : 0 ≤ 1+k*(y-M) := by
    linarith only [hk',mul_le_mul_of_nonneg_left hm hk,mul_nonneg hk hy]
  rw [show (r*x⁻¹+k*(s+x)⁻¹)*(t*s^t) = (1+k*(y-M))*s^t/x by
    unfold y; rw [hr]; field_simp; ring]
  change u ≤ (1+k*(y-M))*(1-y/t)^t ∨ u*(1+y/t)^t ≤ 2*((1+k*(y-M))*(1-y/t)^t) at h
  rw [he,he',div_pow,div_pow] at h
  rcases h with h|h
  · rw [← mul_div_assoc] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) hx h1)
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right
    (by positivity : 0 < (s+x)^t)] at h
  apply (le_div_iff₀ hx).mpr
  rcases le_total u 0 with hu|hu
  · exact (mul_nonpos_of_nonpos_of_nonneg hu hx.le).trans (by positivity)
  linarith only [h,mul_le_mul_of_nonneg_left h2 hu]

end ColoringKnot

theorem coloring_profile_knot_charge {t c : ℕ} {k M z a m : ℝ}
    (ht : 4 ≤ t) (ht' : t < 256) (hz : 0 < z) (hcz : c*z < 1)
    (hc : ∀ j : ℕ, j < c → (j:ℝ)*z ≤ (1-((c:ℝ)-j)*z)^t)
    (hk : 0 ≤ k) (hk' : k ≤ 221/500) (hM : 1 ≤ M) (hM' : M ≤ 1387/1000)
    (ha : 0 < a) (hm : M ≤ m) (hmt : m ≤ t) :
    let s := 1-(c:ℝ)*z
    let v := (t:ℝ)*(a/(s+a))
    let r := (1-k*M)/t
    let f := (1+k*(m-M))*(1-m/t)^t
    let d := (1-m/t)^(t-1)*(k*(1-m/t)-(1+k*(m-M)))
    ∃ C p : ℝ, f+d*(v-m) = C*(t*s^t) ∧
      ∀ j : ℕ, 0 < j → j ≤ c →
        C+p*((s+j*z)⁻¹-(s+a)⁻¹) ≤ r*(j*z)⁻¹+k*(s+j*z)⁻¹ := by
  intro s v r f d
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hs : 0 < s := sub_pos.mpr hcz
  have hs' : 0 < (t:ℝ)*s^t := by positivity
  refine ⟨(f+d*(v-m))/(t*s^t),-(d*s/s^t),(div_mul_cancel₀ _ hs'.ne').symm,?_⟩
  intro j hj _
  let x := (j:ℝ)*z
  have hx : 0 < x := by unfold x; positivity
  let y := (t:ℝ)*(x/(s+x))
  have hy : 0 ≤ y := by unfold y; positivity
  have hyt : y ≤ t := mul_le_of_le_one_right ht0.le ((div_le_one (by positivity)).mpr (by linarith))
  have h1 : x ≤ (s+x)^t := ColoringKnot.core ht hz hcz hc j
  have h2 : 2*x ≤ (s+2*x)^t := by
    simpa [s,x,mul_assoc] using ColoringKnot.core ht hz hcz hc (2*j)
  have hline := coloring_profile_knot_line ht ht' hk hk' hM hM' hm hmt hy hyt
  have hrow := ColoringKnot.row (u:=f+d*(y-m)) ht ht' hs hx hk hk' hM' (r:=r) rfl h1 h2 hline
  apply le_of_mul_le_mul_right _ hs'
  refine le_trans (le_of_eq ?_) hrow
  change ((f+d*(v-m))/(t*s^t)+ -(d*s/s^t)*((s+x)⁻¹-(s+a)⁻¹))*(t*s^t)=f+d*(y-m)
  unfold v y
  field_simp
  ring
