import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileDenseMid
import AFTD.Kb.Tcs.ColoringProfileDenseGrid
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit
import AFTD.Kb.Tcs.ColoringProfileDenseCheck

/-!
# coloring_profile_dense_gap

Topic: information   Node: a679404a44f6

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

For 23≤t in a bounded row range and 0≤tR−M in a checked gap interval, the continuous factor test holds.
-/

set_option maxHeartbeats 3000000
namespace ColoringDense
def gapBound (b : Band) (m : ℚ) : ℚ :=
  (1+m/((1-b.r)*b.J))^b.J
def gap (b : Band) (c : Cell) : Prop :=
  0 ≤ c.m ∧ c.m ≤ c.n ∧ c.n ≤ b.l-11/5 ∧
  gapBound b c.m ≤ c.ea ∧ gapBound b c.n ≤ c.eb ∧
  check b.h b.r (1/b.N) (b.h-c.m) b.h ((1-b.p)/b.N) ((1-b.p)/2) 1
    ⟨b.h-c.m,b.h-c.n⟩ ⟨c.m,c.n⟩
    ⟨(1-b.p)/b.N*c.ea,(1-b.p)/b.N*c.eb⟩ ⟨c.ea,c.eb⟩ c.w
instance (b : Band) (c : Cell) : Decidable (gap b c) := by unfold gap; infer_instance

lemma gap_power {t : ℕ} {R M Q x : ℝ} {b : Band} {c : Cell}
    (hb : Bound t R b) (hm' : M ≤ t*R)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hM : mix ⟨c.m,c.n⟩ x = t*R-M)
    (hQ : Q = (1-R)*t/(t-M)) (hc : gap b c) :
    (Q^t)⁻¹ ≤ mix ⟨c.ea,c.eb⟩ x := by
  have ht := hb.hn.trans hb.hnt
  have ht' : (23:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have htj : (t:ℝ) ≤ b.J := by exact_mod_cast hb.htj
  have hj : 0 < (b.J:ℝ) := ht0.trans_le htj
  have hr := hb.hrr.trans hb.hr
  have hrr : 0 < 1-(b.r:ℝ) := by linarith [hb.hr]
  have hs : 0 < 1-R := by linarith
  have h0 := (Rat.cast_nonneg (K:=ℝ)).mpr hc.1
  have h1 := h0.trans ((Rat.cast_le (K:=ℝ)).mpr hc.2.1)
  have hl := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.1
  have hu := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.2.2.1
  unfold gapBound at hl hu
  push_cast at hl hu
  have h2 := blend_power hx hx' (by positivity) (by positivity) hl hu
  rw [show (1-x)*(1+(c.m:ℝ)/((1-b.r)*b.J))+x*(1+(c.n:ℝ)/((1-b.r)*b.J)) =
    1-(-((t*R-M)/(1-b.r)))/(b.J:ℝ) by rw [← hM]; simp only [mix]; field_simp; ring] at h2
  have hk : 0 ≤ t*R-M := sub_nonneg.mpr hm'
  have h3 := grid_power (n:=t) (m:=b.J) (by omega) hb.htj
    (show -((t*R-M)/(1-b.r)) ≤ (t:ℝ) from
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

lemma gap_price {t R M D b v f c g L P s N h : ℝ} (ht : 0 < t)
    (hb : 2 ≤ b) (hg : 0 ≤ g) (hf : 0 ≤ f) (hc : 0 ≤ c)
    (hv : v ≤ M) (hm : M ≤ t*R) (hr : 0 ≤ 1-R) (hs : 1-R ≤ s)
    (hn : 0 < N) (hnt : N ≤ t) (hh : t*R ≤ h)
    (he : b*(t*R-v)=t*(t*R-M)) (hp : D ≤ P)
    (a : g*P ≤ (t*R-M)*f+c+L) :
    (g*D-L)*((1-R)/b) ≤ s/N*f*(h-v)+s/2*c := by
  have hb0 : 0 < b := by linarith
  have h0 : 0 ≤ s := hr.trans hs
  have hv0 : 0 ≤ t*R-v := by linarith
  have h1 : g*D-L ≤ (t*R-M)*f+c := by linarith only [a,mul_le_mul_of_nonneg_left hp hg]
  apply le_trans (mul_le_mul_of_nonneg_right h1 (div_nonneg hr hb0.le))
  have h2 : ((t*R-M)*f+c)*((1-R)/b) = (1-R)/t*f*(t*R-v)+(1-R)/b*c := by
    field_simp
    linarith only [congrArg (fun z : ℝ => f*(1-R)*z) he]
  rw [h2]
  gcongr
end ColoringDense

set_option maxHeartbeats 2400000
open ColoringDense

theorem coloring_profile_dense_gap {t : ℕ} {R M : ℝ} {b : Band} {c : Cell}
    (hb : Bound t R b) (hc : gap b c)
    (hmin : (c.m:ℝ) ≤ t*R-M) (hmax : t*R-M ≤ c.n) :
    coloring_profile_factor_limit t R M := by
  have ht := hb.hn.trans hb.hnt
  have ht' : (23:ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : 0 < (t:ℝ) := by linarith
  have hn : (23:ℝ) ≤ b.N := by exact_mod_cast hb.hn
  have hn0 : 0 < (b.N:ℝ) := by linarith
  have hnt : (b.N:ℝ) ≤ t := by exact_mod_cast hb.hnt
  have hcm := (Rat.cast_nonneg (K:=ℝ)).mpr hc.1
  have hcn := (Rat.cast_le (K:=ℝ)).mpr hc.2.2.1
  push_cast at hcn
  have hm : 11/5 ≤ M := by linarith only [hcn,hmax,hb.hlo]
  have hm' : M ≤ t*R := by linarith only [hcm,hmin]
  have hr := hb.hrr.trans hb.hr
  have hrr : (b.r:ℝ) < 1 := by linarith [hb.hr]
  have hR : 0 < R := hb.hp.trans_le hb.hpr
  have hs : 0 < 1-R := by linarith
  have hsp : 0 ≤ 1-(b.p:ℝ) := by linarith [hb.hpr]
  have htm : 0 < (t:ℝ)-M := by linarith [mul_pos ht0 hs]
  obtain ⟨x,hx,hx',hM⟩ := coordinate hmin hmax
  let Q := (1-R)*t/(t-M)
  let D := (Q^t)⁻¹
  have hQ : 0 < Q := div_pos (mul_pos hs ht0) htm
  have hq1 : Q ≤ 1 := (div_le_one htm).mpr (by linarith)
  have hpow : D ≤ mix ⟨c.ea,c.eb⟩ x := gap_power hb hm' hx hx' hM rfl hc
  have hd : 0 < D := by unfold D; positivity
  have hu : mix ⟨b.h-c.m,b.h-c.n⟩ x = (b.h:ℝ)-(t*R-M) := by
    rw [← hM]; simp only [mix,Rat.cast_sub]; ring
  refine coloring_profile_dense_check ht hm' hx hx' ?_ hc.2.2.2.2.2
  dsimp only
  rw [hu,hM]
  push_cast
  refine ⟨ht0,hR,hb.hhi,hb.hrr,hrr,one_div_le_one_div_of_le hn0 hnt,
    by linarith,by linarith [hb.hhi],by linarith,?_,?_,?_,Or.inr hm,?_,?_⟩
  · rw [one_div,inv_mul_le_iff₀ hn0]
    linarith [hb.hh]
  · linarith [hb.hr,hb.hhi]
  · linarith [hb.hh]
  · change D*(1-R)*Q/t ≤ _
    have hh : D*(1-R)*Q/t ≤ (1-(b.p:ℝ))/b.N*mix ⟨c.ea,c.eb⟩ x := by
      rw [div_mul_eq_mul_div, mul_comm (1-(b.p:ℝ))]
      apply div_le_div₀ (mul_nonneg (hd.le.trans hpow) hsp) _ hn0 hnt
      exact (mul_le_of_le_one_right (by positivity) hq1).trans
        (mul_le_mul hpow (sub_le_sub_left hb.hpr _) hs.le (hd.le.trans hpow))
    simp only [mix,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,Rat.cast_div,Rat.cast_natCast] at hh ⊢
    linarith only [hh]
  intro v B hv hvm hB heB L g f k hL hg hf hk h
  rw [mul_one] at h
  exact gap_price ht0 hB hg hf hk hvm hm' hs.le (sub_le_sub_left hb.hpr _)
    hn0 hnt hb.hhi heB hpow h
