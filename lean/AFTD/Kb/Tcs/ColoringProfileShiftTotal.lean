import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileShiftCheck
import AFTD.Kb.Tcs.ColoringProfileFactorSingle
import AFTD.Kb.Tcs.ColoringProfileWindowTotal
import AFTD.Kb.Tcs.ColoringProfileBoxBundle
import AFTD.Kb.Tcs.ColoringProfileDenseCover
import AFTD.Kb.Tcs.ColoringProfileDenseMid
import AFTD.Kb.Tcs.ColoringProfileDenseCheck
import AFTD.Kb.Tcs.ColoringProfileDenseGap
import AFTD.Kb.Tcs.ColoringProfileDenseGrid
import AFTD.Kb.Tcs.ColoringProfileFactorDual
import AFTD.Kb.Tcs.F

/-!
# coloring_profile_shift_total

Topic: information   Node: 68a27c7e6839

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For a band of row counts and fixed size k with a verified shifted table, the factor test holds at every tight integer radius for 1.387<M≤tkz.
-/

set_option maxHeartbeats 3000000
namespace ColoringShift
open ColoringDense

structure Spec where
  b : Band
  E : ℚ
  I : ℚ
  Z : ℚ
  P : ℚ
  H : ℚ
  d : ℚ
  L : ℚ

structure Data (t : ℕ) (R : ℝ) (b : Band) : Prop where
  hn : 12 ≤ b.N
  hnt : b.N ≤ t
  htj : t ≤ b.J
  hl : 3 ≤ (b.l:ℝ)
  hlo : (b.l:ℝ) ≤ t*R
  hhi : t*R ≤ (b.h:ℝ)
  hh : (b.h:ℝ) ≤ 7
  hp : 0 < (b.p:ℝ)
  hpr : (b.p:ℝ) ≤ R
  hrr : R ≤ (b.r:ℝ)
  hr : (b.r:ℝ) ≤ 1/3

structure Info (t k : ℕ) (y : ℝ) (a : Spec) : Prop where
  data : Data t (k*y) a.b
  ypos : 0 < y
  ymax : y ≤ a.I
  zpos : 0 ≤ (a.Z:ℝ)
  zmin : (a.Z:ℝ) ≤ t*y
  ytilt : t*y ≤ (a.H:ℝ)*(1-k*y+y)
  epos : 0 ≤ (a.E:ℝ)
  power : 1 ≤ (a.E:ℝ)*t*((1-k*y)*t/((t:ℝ)-1))^(t-1)

def mid (a : Spec) (c : Cell) : Prop :=
  let b := a.b
  4/3 ≤ c.m ∧ c.m ≤ c.n ∧ c.n < b.l ∧ c.eb ≤ c.ea ∧
    ColoringWindow.upper a.E b c.m ≤ c.ea ∧ ColoringWindow.upper a.E b c.n ≤ c.eb ∧
    ColoringShift.check b.h (1/b.N) c.n b.l 1 (b.J/2) ((1-b.r)/b.J)
      a.Z (1-(b.l-c.n)/(b.J-c.n)) ((1-(b.h-c.m)/(b.N-c.m))/b.J) (1-b.p) a.I (2*b.r-a.I)
      ⟨c.m,c.n⟩ ⟨b.l-c.m,b.l-c.n⟩ ⟨c.ea,c.eb⟩
      ⟨c.ea*(1-c.m/b.J),c.eb*(1-c.n/b.J)⟩ c.w
instance (a : Spec) (c : Cell) : Decidable (mid a c) := by unfold mid; infer_instance

def gap (a : Spec) (c : Cell) : Prop :=
  let b := a.b
  0 ≤ c.m ∧ c.m ≤ c.n ∧ c.n ≤ b.l-11/5 ∧
    gapBound b c.m ≤ c.ea ∧ gapBound b c.n ≤ c.eb ∧
    ColoringShift.check b.h (1/b.N) (b.h-c.m) b.h ((1-b.p)/b.N) ((1-b.p)/2) 1
      a.Z (1-c.m/b.J) ((1-c.n/(b.N-b.h))/b.J) (1-b.p) a.I (2*b.r-a.I)
      ⟨b.h-c.m,b.h-c.n⟩ ⟨c.m,c.n⟩ ⟨c.ea/b.N,c.eb/b.N⟩ ⟨c.ea,c.eb⟩ c.w
instance (a : Spec) (c : Cell) : Decidable (gap a c) := by unfold gap; infer_instance

lemma estimate {t : ℕ} {a : Spec} {R M Q x : ℝ} {c : Cell}
    (hE : 0 ≤ (a.E:ℝ))
    (he : 1 ≤ (a.E:ℝ)*t*((1-R)*t/((t:ℝ)-1))^(t-1))
    (hb : Data t R a.b) (hm : 4/3 ≤ M) (hm' : M ≤ t*R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hM : mix ⟨c.m,c.n⟩ x = M)
    (hQ : Q = (1-R)*t/(t-M)) (hc : mid a c) :
    (Q^t)⁻¹*Q/t ≤ mix ⟨c.ea,c.eb⟩ x := by
  have ht := hb.hn.trans hb.hnt
  have ht' : (12:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htj : (t:ℝ) ≤ a.b.J := by exact_mod_cast hb.htj
  have hj : 0 < (a.b.J:ℝ)-1 := by linarith
  have hm7 := hm'.trans (hb.hhi.trans hb.hh)
  have hr := hb.hrr.trans hb.hr
  have hr1 : R < 1 := by linarith
  have hq : 0 < Q := by rw [hQ]; exact div_pos (mul_pos (sub_pos.mpr hr1) ht0) (by linarith)
  have h1 : 1 ≤ (a.E:ℝ)*(1-(M-1)/((t:ℝ)-1))^(t-1) * (t*Q^(t-1)) := by
    have ht1 : 0 < (t:ℝ)-1 := by linarith
    have htm : 0 < (t:ℝ)-M := by linarith
    have hh : (1-R)*t/((t:ℝ)-1)=(1-(M-1)/((t:ℝ)-1))*Q := by
      rw [hQ]
      field_simp
      ring
    rw [hh,mul_pow] at he
    linarith only [he]
  have h2 := grid_power (n:=t-1) (m:=a.b.J-1) (by omega)
    (Nat.sub_le_sub_right hb.htj 1) (a:=M-1)
    (by rw [Nat.cast_sub (by omega),Nat.cast_one]; linarith)
  have htj' := hb.htj
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one] at h2
  have hm0 : 0 ≤ 1-(c.m-1 : ℝ)/(a.b.J-1) := by
    rw [sub_nonneg,div_le_iff₀ hj]
    have hmn := (Rat.cast_le (K:=ℝ)).mpr hc.2.1
    have := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
    linarith [hb.hlo,hb.hhi,hb.hh]
  have hn0 : 0 ≤ 1-(c.n-1 : ℝ)/(a.b.J-1) := by
    rw [sub_nonneg,div_le_iff₀ hj]
    have := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
    linarith [hb.hlo,hb.hhi,hb.hh]
  have hl := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.2.1
  unfold ColoringWindow.upper at hl hu
  push_cast at hl hu
  have h3 := blend_power (n:=a.b.J-1) hx hx' hm0 hn0 le_rfl le_rfl
  have hmx : (1-x)*(1-(c.m-1 : ℝ)/(a.b.J-1))+x*(1-(c.n-1 : ℝ)/(a.b.J-1)) =
      1-(M-1)/((a.b.J:ℝ)-1) := by rw [← hM]; simp only [mix]; ring
  rw [hmx] at h3
  have h4 : (a.E:ℝ)*(1-(M-1)/((t:ℝ)-1))^(t-1) ≤ mix ⟨c.ea,c.eb⟩ x := by
    simp only [mix]
    linarith only [mul_le_mul_of_nonneg_left (h2.trans h3) hE,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hx'),
      mul_le_mul_of_nonneg_left hu hx]
  have heq : (Q^t)⁻¹*Q/t*(t*Q^(t-1)) = 1 := by
    rw [show Q^t=Q^(t-1)*Q by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ t)]]
    field_simp
  apply le_of_mul_le_mul_right _ (show 0 < t*Q^(t-1) by positivity)
  rw [heq]
  exact h1.trans (mul_le_mul_of_nonneg_right h4 (by positivity))

lemma gap_power {t : ℕ} {R M Q x : ℝ} {a : Spec} {c : Cell}
    (hb : Data t R a.b) (hm' : M ≤ t*R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hM : mix ⟨c.m,c.n⟩ x = t*R-M)
    (hQ : Q = (1-R)*t/(t-M)) (hc : gap a c) :
    (Q^t)⁻¹ ≤ mix ⟨c.ea,c.eb⟩ x := by
  have ht := hb.hn.trans hb.hnt
  have ht' : (12:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htj : (t:ℝ) ≤ a.b.J := by exact_mod_cast hb.htj
  have hj : 0 < (a.b.J:ℝ) := ht0.trans_le htj
  have hr := hb.hrr.trans hb.hr
  have hrr : 0 < 1-(a.b.r:ℝ) := by linarith [hb.hr]
  have hs : 0 < 1-R := by linarith
  have h0 := (Rat.cast_nonneg (K:=ℝ)).mpr hc.1
  have h1 := h0.trans ((Rat.cast_le (K:=ℝ)).mpr hc.2.1)
  have hl := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.1
  unfold gapBound at hl hu
  push_cast at hl hu
  have h2 := blend_power hx hx' (by positivity) (by positivity) hl hu
  rw [show (1-x)*(1+(c.m:ℝ)/((1-a.b.r)*a.b.J))+x*(1+(c.n:ℝ)/((1-a.b.r)*a.b.J)) =
    1-(-((t*R-M)/(1-a.b.r)))/(a.b.J:ℝ) by rw [← hM]; simp only [mix]; field_simp; ring] at h2
  have hk : 0 ≤ t*R-M := sub_nonneg.mpr hm'
  have h3 := grid_power (n:=t) (m:=a.b.J) (by omega) hb.htj
    (show -((t*R-M)/(1-a.b.r)) ≤ (t:ℝ) from
      (neg_nonpos.mpr (div_nonneg hk hrr.le)).trans ht0.le)
  rw [← inv_pow]
  have h4 : Q⁻¹ = 1+((t*R-M)/(1-R))/t := by
    rw [hQ,inv_div]
    field_simp
    ring
  rw [h4]
  refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) (h3.trans h2)
  rw [neg_div,sub_neg_eq_add]
  gcongr
  exact hb.hrr

end ColoringShift

set_option maxHeartbeats 2500000
namespace ColoringShift

lemma compare {N t J l h T m n M Q : ℝ}
    (hnt : N ≤ t) (htj : t ≤ J) (hlo : l ≤ T) (hhi : T ≤ h) (hh : h < N)
    (hm : m ≤ M) (hn : M ≤ n) (hnl : n ≤ l)
    (hQ : Q*(t-M) = t-T) :
    1-(h-m)/(N-m) ≤ Q ∧ Q ≤ 1-(l-n)/(J-n) := by
  have he : Q=1-(T-M)/(t-M) := by
    have hv : 0 < t-M := by linarith
    field_simp; linarith only [hQ]
  rw [he]
  have hv : 0 < t-M := by linarith
  have hn0 : 0 < N-M := by linarith
  have hj0 : 0 < J-M := by linarith
  constructor
  · apply sub_le_sub_left
    refine le_trans (div_le_div₀ (by linarith : 0 ≤ h-M)
      (sub_le_sub_right hhi M) hn0 (sub_le_sub_right hnt M)) ?_
    rw [div_le_div_iff₀ hn0 (by linarith)]
    linarith only [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hh.le)]
  apply sub_le_sub_left
  refine le_trans ?_ (div_le_div₀ (by linarith : 0 ≤ T-M)
    (sub_le_sub_right hlo M) hv (sub_le_sub_right htj M))
  rw [div_le_div_iff₀ (by linarith) hj0]
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (show 0 ≤ J-l by linarith)]

lemma compare_gap {N t J h T m n M Q : ℝ}
    (hnt : N ≤ t) (htj : t ≤ J) (hhi : T ≤ h) (hh : h < N)
    (hm0 : 0 ≤ m) (hm : m ≤ T-M) (hn : T-M ≤ n) (hM : 0 ≤ M)
    (hQ : Q*(t-M) = t-T) :
    1-n/(N-h) ≤ Q ∧ Q ≤ 1-m/J := by
  have hv : 0 < t-M := by linarith
  have he : Q=1-(T-M)/(t-M) := by field_simp; linarith only [hQ]
  rw [he]
  constructor
  · exact sub_le_sub_left (div_le_div₀ (by linarith) hn (sub_pos.mpr hh) (by linarith)) _
  exact sub_le_sub_left (div_le_div₀ (hm0.trans hm) hm hv (by linarith)) _

end ColoringShift

set_option maxHeartbeats 3500000
open ColoringDense
theorem coloring_profile_shift_mid {t k : ℕ} {M y : ℝ} {a : ColoringShift.Spec} {c : Cell}
    (ha : ColoringShift.Info t k y a) (hc : ColoringShift.mid a c)
    (hmin : (c.m:ℝ) ≤ M) (hmax : M ≤ c.n) (hH : (a.H:ℝ) ≤ M) :
    coloring_profile_factor_test t k y M := by
  have hb := ha.data
  let R := (k:ℝ)*y
  have hE := ha.epos
  have he := ha.power
  have ht := hb.hn.trans hb.hnt
  have ht' : (12:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htj : (t:ℝ) ≤ a.b.J := by exact_mod_cast hb.htj
  have hj : 0 < (a.b.J:ℝ) := ht0.trans_le htj
  have hn : (12:ℝ) ≤ a.b.N := by exact_mod_cast hb.hn
  have hn0 : 0 < (a.b.N:ℝ) := by linarith
  have hm1 := (Rat.cast_le (K:=ℝ)).mpr hc.1
  push_cast at hm1
  have hm := hm1.trans hmin
  have hnl := (Rat.cast_lt (K:=ℝ)).mpr hc.2.2.1
  have hm' := (hmax.trans hnl.le).trans hb.hlo
  have hn7 := hnl.le.trans (hb.hlo.trans (hb.hhi.trans hb.hh))
  have hr := hb.hrr.trans hb.hr
  have hrr : (a.b.r:ℝ) < 1 := by linarith [hb.hr]
  have hR : 0 < R := hb.hp.trans_le hb.hpr
  have hs : 0 < 1-R := by linarith
  have hsp : 0 ≤ 1-(a.b.p:ℝ) := by linarith [hb.hpr]
  have htm : 0 < (t:ℝ)-M := by linarith [mul_pos ht0 hs]
  obtain ⟨x,hx,hx',hM⟩ := coordinate hmin hmax
  let Q := (1-R)*t/(t-M)
  let D := (Q^t)⁻¹
  have hQ := div_pos (mul_pos hs ht0) htm
  have hQe : Q*(t-M) = t-t*R := by unfold Q; rw [div_mul_cancel₀ _ htm.ne']; ring
  have heq := scaled (D:=D) ht0 hQ hQe
  have hpow := ColoringShift.estimate hE he hb hm hm' hx hx' hM (show Q=_ from rfl) hc
  have hpow' : 0 < D*Q/(t:ℝ) := by unfold D Q; positivity
  have hpc : (1-R)/t*D ≤ (1-x)*(c.ea:ℝ)*(1-(c.m:ℝ)/a.b.J)+x*(c.eb:ℝ)*(1-(c.n:ℝ)/a.b.J) := by
    rw [heq]
    have hle := one_div_le_one_div_of_le ht0 htj
    have hmu : 1-M/t ≤ 1-M/a.b.J := by
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_left (by linarith) ht0 htj
    refine (mul_le_mul hpow hmu (sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith)))
      (hpow'.le.trans hpow)).trans ?_
    have hdiff := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.1
    rw [← hM]
    simp only [mix]
    have hcor := mul_nonneg (mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hx'))
      (sub_nonneg.mpr hdiff)) (sub_nonneg.mpr (hmin.trans hmax))
    apply le_of_mul_le_mul_right _ hj
    field_simp
    linarith only [hcor]
  have hp := ha.ytilt.trans (mul_le_mul_of_nonneg_right hH (add_pos hs ha.ypos).le)
  have hnT : (a.b.N:ℝ) ≤ t := by exact_mod_cast hb.hnt
  have hh : (a.b.h:ℝ) < a.b.N := by linarith [hb.hh]
  have ⟨hlo,hhi⟩ := ColoringShift.compare hnT htj hb.hlo hb.hhi hh hmin hmax hnl.le hQe
  refine coloring_profile_shift_check (by omega) hm' ha.ymax hp hx hx' ?_ hc.2.2.2.2.2.2
  dsimp only
  rw [hM]
  push_cast
  refine ⟨ht0,hR,by linarith,hb.hhi,one_div_le_one_div_of_le hn0 hnT,by linarith,
    le_rfl,hmax,?_,?_,sub_le_sub_left hb.hpr _,hpow,inv_pos.mpr (pow_pos hQ _),hQ,
    ha.ypos,ha.zpos,ha.zmin,?_,hhi,div_le_div₀ hQ.le hlo ht0 htj,?_⟩
  · rw [one_div,inv_mul_lt_iff₀ hn0]; linarith
  · rw [one_div,inv_mul_le_iff₀ hn0]; linarith
  · change t*y ≤ M*Q
    apply le_of_mul_le_mul_right _ htm
    change t*y ≤ M*(1-R+y) at hp
    linarith only [mul_le_mul_of_nonneg_left hp ht0.le,congrArg (fun v : ℝ => M*v) hQe]
  intro v B hv hvm hB heB L g f k hL hg hf hk h
  have hw : (1-(a.b.r:ℝ))/a.b.J ≤ (1-R)/t := div_le_div₀
    hs.le (sub_le_sub_left hb.hrr _) ht0 htj
  have h1 := midprice ht0 hB hL hg hf hk (hmax.trans_lt hnl) hb.hlo hvm heB hpc hw
  simp only [mix,Rat.cast_sub,Rat.cast_mul,Rat.cast_one,Rat.cast_natCast,Rat.cast_div] at h
  have h2 : (1-x)*((a.b.l:ℝ)-c.m)+x*((a.b.l:ℝ)-c.n) = a.b.l-M := by
    rw [← hM]; simp only [mix]; ring
  rw [h2] at h
  refine (h1 (by linarith only [h])).trans ?_
  rw [one_mul]
  gcongr

set_option maxHeartbeats 3000000
open ColoringDense
theorem coloring_profile_shift_gap {t k : ℕ} {M y : ℝ} {a : ColoringShift.Spec} {c : Cell}
    (ha : ColoringShift.Info t k y a) (hc : ColoringShift.gap a c)
    (hmin : (c.m:ℝ) ≤ t*(k*y)-M) (hmax : t*(k*y)-M ≤ c.n) (hH : (a.H:ℝ) ≤ M) :
    coloring_profile_factor_test t k y M := by
  have hb := ha.data
  let R := (k:ℝ)*y
  change (c.m:ℝ) ≤ t*R-M at hmin
  change t*R-M ≤ c.n at hmax
  have ht := hb.hn.trans hb.hnt
  have ht' : (12:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hn : (12:ℝ) ≤ a.b.N := by exact_mod_cast hb.hn
  have hn0 : 0 < (a.b.N:ℝ) := by linarith
  have hnt : (a.b.N:ℝ) ≤ t := by exact_mod_cast hb.hnt
  have hcm := (Rat.cast_nonneg (K:=ℝ)).mpr hc.1
  have hcn := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.1
  push_cast at hcn
  have hm : 11/5 ≤ M := by linarith only [hcn,hmax,hb.hlo]
  have hm' : M ≤ t*R := by linarith only [hcm,hmin]
  have hr := hb.hrr.trans hb.hr
  have hrr : (a.b.r:ℝ) < 1 := by linarith [hb.hr]
  have hR : 0 < R := hb.hp.trans_le hb.hpr
  have hs : 0 < 1-R := by linarith
  have hsp : 0 ≤ 1-(a.b.p:ℝ) := by linarith [hb.hpr]
  have htm : 0 < (t:ℝ)-M := by linarith [mul_pos ht0 hs]
  obtain ⟨x,hx,hx',hM⟩ := coordinate hmin hmax
  let Q := (1-R)*t/(t-M)
  let D := (Q^t)⁻¹
  have hQ : 0 < Q := div_pos (mul_pos hs ht0) htm
  have hq1 : Q ≤ 1 := (div_le_one htm).mpr (by linarith)
  have hpow : D ≤ mix ⟨c.ea,c.eb⟩ x := ColoringShift.gap_power hb hm' hx hx' hM rfl hc
  have hd : 0 < D := by unfold D; positivity
  have hu : mix ⟨a.b.h-c.m,a.b.h-c.n⟩ x = (a.b.h:ℝ)-(t*R-M) := by
    rw [← hM]; simp only [mix,Rat.cast_sub]; ring
  have hp := ha.ytilt.trans (mul_le_mul_of_nonneg_right hH (add_pos hs ha.ypos).le)
  have htj : (t:ℝ) ≤ a.b.J := by exact_mod_cast hb.htj
  have hh : (a.b.h:ℝ) < a.b.N := by linarith [hb.hh]
  have hQe : Q*(t-M) = t-t*R := by unfold Q; rw [div_mul_cancel₀ _ htm.ne']; ring
  have ⟨hlo,hhi⟩ := ColoringShift.compare_gap hnt htj hb.hhi hh hcm hmin hmax (by linarith) hQe
  refine coloring_profile_shift_check (by omega) hm' ha.ymax hp hx hx' ?_ hc.2.2.2.2.2
  dsimp only
  rw [hu,hM]
  push_cast
  refine ⟨ht0,hR,by linarith,hb.hhi,one_div_le_one_div_of_le hn0 hnt,
    by linarith,by linarith [hb.hhi],by linarith,?_,?_,sub_le_sub_left hb.hpr _,?_,
    hd,hQ,ha.ypos,ha.zpos,ha.zmin,?_,hhi,div_le_div₀ hQ.le hlo ht0 htj,?_⟩
  · rw [one_div,inv_mul_lt_iff₀ hn0]; linarith
  · rw [one_div,inv_mul_le_iff₀ hn0]; linarith
  · have hh : D*Q/t ≤ mix ⟨c.ea,c.eb⟩ x/a.b.N :=
      div_le_div₀ (hd.le.trans hpow)
        ((mul_le_of_le_one_right hd.le hq1).trans hpow) hn0 hnt
    change D*Q/t ≤ _
    simp only [mix,Rat.cast_div,Rat.cast_natCast] at hh ⊢
    refine hh.trans (le_of_eq ?_)
    ring
  · change t*y ≤ M*Q
    apply le_of_mul_le_mul_right _ htm
    change t*y ≤ M*(1-R+y) at hp
    linarith only [mul_le_mul_of_nonneg_left hp ht0.le,congrArg (fun v : ℝ => M*v) hQe]
  intro v B hv hvm hB heB L g f k hL hg hf hk h
  rw [mul_one] at h
  exact gap_price ht0 hB hg hf hk hvm hm' hs.le (sub_le_sub_left hb.hpr _)
    hn0 hnt hb.hhi heB hpow h

set_option maxHeartbeats 3200000
namespace ColoringShift

def near (a : Spec) (k : ℕ) : Prop :=
  let o := 1-a.b.r+a.b.p/k
  let y := 1-a.L*(1-2*a.b.r+a.b.p/k)
  let ok := fun v : ℚ => v*y < 2*o*(1+a.d*(v-a.H))
  a.H ≤ 1387/1000 ∨
  (0 < a.P ∧ 0 ≤ a.L ∧ a.L ≤ 1/2 ∧ a.L ≤ 1-1/a.P ∧
   0 ≤ a.d ∧ a.d*a.H ≤ 1 ∧ a.H < a.b.l ∧
   (a.d+1/(a.b.l-a.H))*(1+a.H-a.P) < 1 ∧ ok a.P ∧ ok a.b.h)
instance (a : Spec) (k : ℕ) : Decidable (near a k) := by unfold near; infer_instance

lemma spread {P T v o X d H : ℝ} (hp : P ≤ v) (hv : v ≤ T)
    (h1 : P*X < 2*o*(1+d*(P-H))) (h2 : T*X < 2*o*(1+d*(T-H))) :
    v*X < 2*o*(1+d*(v-H)) := by
  rcases hp.eq_or_lt with e|e
  · rwa [← e]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ T-P by linarith)
  linarith only [mul_lt_mul_of_pos_left h2 (sub_pos.mpr e),
    mul_le_mul_of_nonneg_left h1.le (sub_nonneg.mpr hv)]

end ColoringShift

theorem coloring_profile_shift_near {t k : ℕ} {a : ColoringShift.Spec} {M y : ℝ}
    (hk : 2 ≤ k) (ha : ColoringShift.Info t k y a) (hn : ColoringShift.near a k)
    (hmin : (a.P:ℝ)*(1-k*y+y) ≤ t*y)
    (hcore : ∀ j : ℕ, j < k → (j:ℝ)*y ≤ (1-((k:ℝ)-j)*y)^t)
    (hm : 1387/1000 < M) (hH : M ≤ a.H) : coloring_profile_factor_test t k y M := by
  have hb := ha.data
  have ht := hb.hn.trans hb.hnt
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hy := ha.ypos
  let R := (k:ℝ)*y
  let T := (t:ℝ)*R
  let q := 1-R+y
  have hR := hb.hrr
  have hr : R < 1 := (hR.trans hb.hr).trans_lt (by norm_num)
  have hq : 0 < q := add_pos (sub_pos.mpr hr) hy
  let p := (t:ℝ)*y/q
  have hp : p*q=t*y := div_mul_cancel₀ _ hq.ne'
  have hpp : (a.P:ℝ) ≤ p := (le_div_iff₀ hq).mpr hmin
  have hpH : p ≤ a.H := (div_le_iff₀ hq).mpr ha.ytilt
  have hT := hb.hhi
  rcases hn with h|h
  · have : (a.H:ℝ) ≤ 1387/1000 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h
    linarith
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hp0 : 0 < (a.P:ℝ) := by exact_mod_cast h0
  have hL : 0 ≤ (a.L:ℝ) := by exact_mod_cast h1
  have hL' : (a.L:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K:=ℝ)).mpr h2
  have hLp : (a.L:ℝ) ≤ 1-1/a.P := by simpa using (Rat.cast_le (K:=ℝ)).mpr h3
  have hd : 0 ≤ (a.d:ℝ) := by exact_mod_cast h4
  have hd' : (a.d:ℝ)*a.H ≤ 1 := by exact_mod_cast h5
  have hHl : (a.H:ℝ) < a.b.l := by exact_mod_cast h6
  have hlt : (a.H:ℝ) < T := hHl.trans_le hb.hlo
  have hmt : M < T := hH.trans_lt hlt
  have hPh := hpp.trans hpH
  have h7' := (Rat.cast_lt (K:=ℝ)).mpr h7
  have h8' := (Rat.cast_lt (K:=ℝ)).mpr h8
  have h9' := (Rat.cast_lt (K:=ℝ)).mpr h9
  push_cast at h7' h8' h9'
  have hpl : (a.b.p:ℝ)/k ≤ y := (div_le_iff₀ hk0).mpr (by rw [mul_comm]; exact hb.hpr)
  have he : 0 < 1-(a.b.r:ℝ)+a.b.p/k :=
    add_pos (by linarith [hb.hr]) (div_pos hb.hp hk0)
  have haux (v : ℝ) (hv : (a.P:ℝ) ≤ v) (hv' : v ≤ a.b.h) :
      v*(1-a.L*(1-2*R+y)) < 2*q*(1+a.d*(v-M)) := by
    have hsmall := ColoringShift.spread hv hv' h8' h9'
    have hv0 := hp0.trans_le hv
    have hl : 1-2*(a.b.r:ℝ)+a.b.p/k ≤ 1-2*R+y := by
      unfold R; linarith only [hR,hpl]
    have hq' : 1-(a.b.r:ℝ)+a.b.p/k ≤ q := by
      unfold q R; linarith only [hR,hpl]
    have hpos : 0 ≤ 1+a.d*(v-a.H) := by
      linarith only [hd',mul_nonneg hd hv0.le]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (mul_le_mul_of_nonneg_left hl hL) 1) hv0.le) (hsmall.trans_le ?_)
    gcongr
  refine coloring_profile_factor_single (R:=R) (T:=T) (by omega) hk hy rfl hr rfl hp hmt
    (by have h : T ≤ 7 := hb.hhi.trans hb.hh; linarith) hcore hL hL'
    (hLp.trans (sub_le_sub_left (one_div_le_one_div_of_le hp0 hpp) 1)) hd
    ((mul_le_mul_of_nonneg_left hH hd).trans hd') ?_
    (haux p hpp ((hpH.trans hlt.le).trans hT)) (haux T (hPh.trans hlt.le) hT)
  have hdiff : (a.b.l:ℝ)-a.H ≤ T-M := sub_le_sub hb.hlo hH
  have hle := one_div_le_one_div_of_le (sub_pos.mpr hHl) hdiff
  have h0 : 0 ≤ (a.d:ℝ)+1/(T-M) := add_nonneg hd (one_div_nonneg.mpr (sub_nonneg.mpr hmt.le))
  have h1 : 0 ≤ 1+(a.H:ℝ)-a.P := by linarith
  exact lt_of_le_of_lt (le_trans (mul_le_mul_of_nonneg_left
    (by linarith : 1+(M-p) ≤ 1+(a.H:ℝ)-a.P) h0)
    (mul_le_mul_of_nonneg_right (add_le_add_right hle (a.d:ℝ)) h1)) h7'

set_option maxHeartbeats 3200000
namespace ColoringShift
open ColoringDense

def left (n : ℕ) : ℚ := (n:ℚ)/1000000000-1/100000000
def right (n : ℕ) : ℚ := (n:ℚ)/1000000000+1/100000000
def grid (a : Spec) (t k n : ℕ) : Prop :=
  let e := left n
  let F := right n
  ColoringBox.bracket t k e F ∧
    a.b.l ≤ t*(k*e) ∧ t*(k*F) ≤ a.b.h ∧ a.b.p ≤ k*e ∧ k*F ≤ a.b.r ∧
    a.Z ≤ t*e ∧ F ≤ a.I ∧ a.P*(1-k*e+e) ≤ t*e ∧ t*F ≤ a.H*(1-k*F+F) ∧
    1 ≤ a.E*t*((1-k*F)*t/((t:ℚ)-1))^(t-1)
instance (a : Spec) (t k n : ℕ) : Decidable (grid a t k n) := by unfold grid; infer_instance

def scan (a : Spec) (k i : ℕ) : List ℕ → Bool
  | [] => decide (a.b.J < i)
  | n::ns => decide (grid a i k n) && scan a k (i+1) ns

lemma find {a : Spec} {t i k : ℕ} {ns : List ℕ}
    (ht : i ≤ t) (ht' : t ≤ a.b.J) (h : scan a k i ns = true) :
    ∃ n, grid a t k n := by
  induction ns generalizing i with
  | nil => simp [scan] at h; omega
  | cons n ns ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases ht.eq_or_lt with he|he
    · subst i; exact ⟨_,h.1⟩
    exact ih he h.2

def total (k : ℕ) (a : Spec) (ns : List ℕ) (s : ℚ) (m g : List Cell) : Prop :=
  2 ≤ k ∧ 12 ≤ a.b.N ∧ 3 ≤ a.b.l ∧ a.b.h ≤ 7 ∧ 0 < a.b.p ∧ a.b.r ≤ 1/3 ∧
  0 ≤ a.E ∧ 0 ≤ a.P ∧ 0 ≤ a.Z ∧ 0 ≤ a.H ∧ scan a k a.b.N ns = true ∧ near a k ∧
  chain (fun u => decide (mid a u)) a.H s m = true ∧
  chain (fun u => decide (gap a u)) 0 (a.b.h-s) g = true
instance (k : ℕ) (a : Spec) (ns : List ℕ) (s : ℚ) (m g : List Cell) :
    Decidable (total k a ns s m g) := by unfold total; infer_instance
end ColoringShift

open ColoringDense

theorem coloring_profile_shift_total {t k : ℕ} {a : ColoringShift.Spec} {s : ℚ}
    {ns : List ℕ} {m g : List Cell} {y M : ℝ}
    (h : ColoringShift.total k a ns s m g) (hnt : a.b.N ≤ t) (htj : t ≤ a.b.J)
    (hy : 0 < y) (hcy : k*y < 1)
    (hcore : ∀ j : ℕ, j < k → (j:ℝ)*y ≤ (1-((k:ℝ)-j)*y)^t)
    (heq : ∃ j : ℕ, j < k ∧ (j:ℝ)*y = (1-((k:ℝ)-j)*y)^t)
    (hm : 1387/1000 < M) (hm' : M ≤ t*(k*y)) :
    coloring_profile_factor_test t k y M := by
  obtain ⟨hk,hn,hl,hh,hp,hr,hE,hP,hZ,hH,hg,hnear,hmid,hgap⟩ := h
  obtain ⟨n,hbr,hlo,hhi,hpr,hrr,hzx,hi,hmin,hmax,hpow⟩ := ColoringShift.find hnt htj hg
  obtain ⟨he,hf⟩ := ColoringBox.radius hbr hy hcy hcore heq
  have ht0 : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have ht1 : 0 < (t:ℝ)-1 := by
    have hh : (12:ℝ) ≤ t := by exact_mod_cast hn.trans hnt
    linarith
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hk0 := Nat.cast_nonneg (α:=ℝ) k
  have h1 := mul_le_mul_of_nonneg_left he hk0
  have h2 := mul_le_mul_of_nonneg_left hf hk0
  have hd : ColoringShift.Data t (k*y) a.b :=
    ⟨hn,hnt,htj,by exact_mod_cast hl,
     le_trans (by exact_mod_cast hlo) (mul_le_mul_of_nonneg_left h1 ht0.le),
     le_trans (mul_le_mul_of_nonneg_left h2 ht0.le) (by exact_mod_cast hhi),
     by exact_mod_cast hh,by exact_mod_cast hp,le_trans (by exact_mod_cast hpr) h1,
     le_trans h2 (by exact_mod_cast hrr),by simpa using (Rat.cast_le (K:=ℝ)).mpr hr⟩
  have hE' : 0 ≤ (a.E:ℝ) := by exact_mod_cast hE
  have hP' : 0 ≤ (a.P:ℝ) := by exact_mod_cast hP
  have hH' : 0 ≤ (a.H:ℝ) := by exact_mod_cast hH
  have hmin' := (Rat.cast_le (K:=ℝ)).mpr hmin
  have hmax' := (Rat.cast_le (K:=ℝ)).mpr hmax
  have hpow' := (Rat.cast_le (K:=ℝ)).mpr hpow
  push_cast at hmin' hmax' hpow'
  have info : ColoringShift.Info t k y a := by
    refine ⟨hd,hy,hf.trans (by exact_mod_cast hi),by exact_mod_cast hZ,
      le_trans (by exact_mod_cast hzx) (mul_le_mul_of_nonneg_left he ht0.le),?_,hE',?_⟩
    · have hl : 1-k*(ColoringShift.right n:ℝ)+ColoringShift.right n ≤ 1-k*y+y := by
        linarith only [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hf)]
      exact (mul_le_mul_of_nonneg_left hf ht0.le).trans (hmax'.trans
        (mul_le_mul_of_nonneg_left hl hH'))
    have hF : k*(ColoringShift.right n:ℝ) < 1 := by exact_mod_cast hbr.2.1
    have : 0 < 1-k*(ColoringShift.right n:ℝ) := sub_pos.mpr hF
    apply hpow'.trans
    gcongr
  rcases le_or_gt M (a.H:ℝ) with h|h
  · have hl : 1-k*y+y ≤ 1-k*(ColoringShift.left n:ℝ)+ColoringShift.left n := by
      linarith only [mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr he)]
    exact coloring_profile_shift_near hk info hnear
      ((mul_le_mul_of_nonneg_left hl hP').trans
        (hmin'.trans (mul_le_mul_of_nonneg_left he ht0.le))) hcore hm h
  rcases le_or_gt M (s:ℝ) with h1|h1
  · obtain ⟨u,hu,hmin,hmax⟩ := chain_member hmid h.le h1
    exact coloring_profile_shift_mid info (of_decide_eq_true hu) hmin hmax h.le
  obtain ⟨u,hu,hmin,hmax⟩ := chain_member hgap
    (show ((0:ℚ):ℝ) ≤ t*(k*y)-M by push_cast; linarith)
    (by push_cast; linarith only [hd.hhi,h1])
  exact coloring_profile_shift_gap info (of_decide_eq_true hu) hmin hmax h.le
