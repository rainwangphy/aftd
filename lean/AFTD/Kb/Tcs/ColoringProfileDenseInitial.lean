import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorDirectBand
import AFTD.Kb.Tcs.ColoringProfileFactorDirectPower
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit

/-!
# coloring_profile_dense_initial

Topic: information   Node: 962403c094e0

Provenance: helper lemma. Toward the dense factor bound for OP-3937, arXiv:2612.27023, Conjecture VII.14.

The continuous factor test holds from 51/50 to 4/3 for 23≤t<256 at tR=t(1−p)+p+1/10000 with tp^(t−1)=1 and p>0.
-/

set_option maxHeartbeats 3000000
theorem ColoringDense.band {t N U : ℕ} {p l h R M k : ℝ}
    (hn : 4 ≤ N) (hnt : N ≤ t) (htu : t ≤ U)
    (hp : 0 < p) (he : t*p^(t-1)=1) (hT : t*R=t*(1-p)+p+1/10000)
    (hm : 51/50 ≤ M) (hm' : M ≤ 4/3)
    (hl : 2 ≤ l) (hlh : l ≤ h) (hh : h+1/10000 ≤ 7) (hh' : h+1/10000 < N)
    (hp' : h ≤ 1+2/5*((N : ℝ)-1))
    (h1 : 1 ≤ (N : ℝ)*(1-(l-1)/(N-1 : ℝ))^(N-1))
    (h2 : (U : ℝ)*(1-(h-1)/(U-1 : ℝ))^(U-1) ≤ 1)
    (hk : 0 ≤ k) (hk' : k ≤ 1/2)
    (hd : k ≤ 3/4+1/((U : ℝ)-1)-1/(l-4/3))
    (ha : 0 < 2*(1-k*(4/3))-(1-2*k)*(h+1/10000))
    (hb : (2*k*((N : ℝ)-(h+1/10000))-N)^2 <
      8*((N : ℝ)-(h+1/10000))*(1-k*(4/3))) :
    3/5 ≤ p ∧ R < 1 ∧ 2 ≤ t*R ∧ t*R ≤ 7 ∧
    0 ≤ k ∧ k*M ≤ 1 ∧ k*M*(t-M)*(t*R-M) ≤ t*(t*R-M)-M*(t-M) ∧
    ∀ a : ℝ, 0 < a → a ≤ R →
      t*a < 2*(1-R+a)^2*(1+k*(t*(a/(1-R+a))-M)) := by
  obtain ⟨hlo,hhi⟩ := ColoringFactor.grid_bounds hn hnt htu hp he (by linarith only [hh']) hlh h1 h2
  have hn' : (4 : ℝ) ≤ N := by exact_mod_cast hn
  have hnt' : (N : ℝ) ≤ t := by exact_mod_cast hnt
  have htu' : (t : ℝ) ≤ U := by exact_mod_cast htu
  have ht : 0 < (t : ℝ) := by linarith
  have hr : R < 1 := lt_of_mul_lt_mul_left (by linarith) ht.le
  have hpm : 3/5 ≤ p := by
    apply le_of_mul_le_mul_left _ (show 0 < (t : ℝ)-1 by linarith)
    linarith only [hhi,hp',hnt']
  have hkm : k*M ≤ 1 := by linarith only [hk',mul_le_mul_of_nonneg_left hm' hk]
  refine ⟨hpm,hr,by linarith,by linarith,hk,hkm,?_,?_⟩
  · have hM : 0 < M := by linarith
    have htm : 0 < (t : ℝ)-M := by linarith
    have hTm : 0 < t*R-M := by linarith
    have ha' : 3/4 ≤ 1/M := (le_div_iff₀ hM).mpr (by linarith)
    have hb' := one_div_le_one_div_of_le htm (show (t : ℝ)-M ≤ U-1 by linarith)
    have hc' := one_div_le_one_div_of_le (show 0 < l-4/3 by linarith)
      (show l-4/3 ≤ t*R-M by linarith)
    have hi : k ≤ 1/M+1/((t : ℝ)-M)-1/(t*R-M) := by linarith only [hd,ha',hb',hc']
    field_simp at hi
    linarith only [hi]
  intro a hpos hle
  let q := 1-R+a
  let v := t*(a/q)
  let W := h+1/10000
  have hq : 0 < q := by unfold q; linarith
  have htW : t*R ≤ W := by unfold W; linarith
  have hvr : v ≤ t*R := by
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [div_le_iff₀ hq]
    unfold q
    linarith only [mul_nonneg (sub_nonneg.mpr hle) (sub_nonneg.mpr hr.le)]
  have hv := hvr.trans htW
  have hlinear : 0 ≤ 2*(1+k*(v-4/3))-v := by
    change 0 < 2*(1-k*(4/3))-(1-2*k)*W at ha
    linarith only [ha,mul_nonneg (show 0 ≤ 1-2*k by linarith) (sub_nonneg.mpr hv)]
  have hbase : 0 < 1+k*(v-4/3) := by
    have hv' : 0 < v := by unfold v; positivity
    linarith
  have hquad : v*((N : ℝ)-v) < 2*(N-W)*(1+k*(v-4/3)) := by
    change (2*k*((N : ℝ)-W)-N)^2 < 8*(N-W)*(1-k*(4/3)) at hb
    linarith only [hb,sq_nonneg (2*v+2*k*((N : ℝ)-W)-N)]
  have hfinal : v*((t : ℝ)-v) < 2*((t : ℝ)-t*R)*(1+k*(v-M)) := by
    linarith only [hquad,mul_nonneg (sub_nonneg.mpr hnt') hlinear,
      mul_nonneg (sub_nonneg.mpr htW) hbase.le,
      mul_nonneg (show 0 ≤ (t : ℝ)-t*R by linarith)
        (mul_nonneg hk (sub_nonneg.mpr hm'))]
  have hqv : q*v = t*a := by unfold v; field_simp
  have hqe : q*((t : ℝ)-v) = t-t*R := by rw [mul_sub,hqv]; unfold q; ring
  rw [← hqe] at hfinal
  have htv : 0 < (t : ℝ)-v := by unfold W at hv; linarith
  apply lt_of_mul_lt_mul_right _ htv.le
  change t*a*(t-v) < 2*q^2*(1+k*(v-M))*(t-v)
  rw [← hqv]
  linarith only [mul_lt_mul_of_pos_left hfinal hq]

theorem coloring_profile_dense_initial {t : ℕ} {p R M : ℝ}
    (ht : 23 ≤ t) (ht' : t < 256)
    (hp : 0 < p) (he : t*p^(t-1)=1)
    (hT : t*R=t*(1-p)+p+1/10000) (hm : 51/50 ≤ M) (hm' : M ≤ 4/3) :
    coloring_profile_factor_limit t R M := by
  suffices h : ∃ k : ℝ, 3/5 ≤ p ∧ R < 1 ∧ 2 ≤ t*R ∧ t*R ≤ 7 ∧
      0 ≤ k ∧ k*M ≤ 1 ∧ k*M*(t-M)*(t*R-M) ≤ t*(t*R-M)-M*(t-M) ∧
      ∀ a : ℝ, 0 < a → a ≤ R →
        t*a < 2*(1-R+a)^2*(1+k*(t*(a/(1-R+a))-M)) by
    obtain ⟨k,hp',hr,hlo,hhi,hk,hkm,hd,hshort⟩ := h
    have ht0 : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have ht' : (23 : ℝ) ≤ t := by exact_mod_cast ht
    have hpw := coloring_profile_factor_direct_power (by omega : 4 ≤ t) hp' he hT hr
      (show (51:ℝ)/50 ≤ 51/50 from le_rfl) (by norm_num)
    have hle := (ColoringFactor.rising_power (by omega : 4 ≤ t) (by norm_num)
      hm (by linarith) (sub_pos.mpr hr)).2
    apply coloring_profile_factor_limit_direct (by omega) hr (by linarith) (by linarith) hk hkm hd _ hshort
    linarith only [mul_le_mul_of_nonneg_left hle ht0.le,
      mul_lt_mul_of_pos_left hpw (show 0 < M by linarith)]
  by_cases h34 : t ≤ 34
  · refine ⟨392/1000, ColoringDense.band (N:=23) (U:=34)
      (l:=1961/500) (h:=869/200) (by decide) (by omega) h34 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h61 : t ≤ 61
  · refine ⟨425/1000, ColoringDense.band (N:=35) (U:=61)
      (l:=35/8) (h:=2487/500) (by decide) (by omega) h61 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h255 : t ≤ 255
  · refine ⟨452/1000, ColoringDense.band (N:=62) (U:=255)
      (l:=499/100) (h:=3241/500) (by decide) (by omega) h255 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  omega
