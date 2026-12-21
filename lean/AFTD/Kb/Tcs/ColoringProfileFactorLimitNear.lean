import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileFactorLimitDirect
import AFTD.Kb.Tcs.ColoringProfileFactorDirectBand
import AFTD.Kb.Tcs.ColoringProfileFactorDirectPower
import AFTD.Kb.Tcs.ColoringProfileFactorOfLimit

/-!
# coloring_profile_factor_limit_near

Topic: information   Node: 3fe937b32bd0

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

Let 4≤t<256, p>0, tp^(t−1)=1 and tR=t(1−p)+p+1/10000. At every mass 51/50≤M≤23/20, the continuous factor limit test holds with p≥3/5, R<1 and 2≤tR≤7.
-/

theorem coloring_profile_factor_limit_near {t : ℕ} {p R M : ℝ}
    (ht : 4 ≤ t) (ht' : t < 256)
    (hp : 0 < p) (he : t*p^(t-1)=1)
    (hT : t*R=t*(1-p)+p+1/10000) (hm : 51/50 ≤ M) (hm' : M ≤ 23/20) :
    3/5 ≤ p ∧ R < 1 ∧ 2 ≤ t*R ∧ t*R ≤ 7 ∧ coloring_profile_factor_limit t R M := by
  suffices h : ∃ k : ℝ, 3/5 ≤ p ∧ R < 1 ∧ 2 ≤ t*R ∧ t*R ≤ 7 ∧
      0 ≤ k ∧ k*M ≤ 1 ∧ k*M*(t-M)*(t*R-M) ≤ t*(t*R-M)-M*(t-M) ∧
      ∀ a : ℝ, 0 < a → a ≤ R →
        t*a < 2*(1-R+a)^2*(1+k*(t*(a/(1-R+a))-M)) by
    obtain ⟨k,hp',hr,hlo,hhi,hk,hkm,hd,hshort⟩ := h
    exact ⟨hp',hr,hlo,hhi,coloring_profile_factor_limit_direct ht hr (by linarith)
      (by linarith) hk hkm hd (coloring_profile_factor_direct_power ht hp' he hT hr hm hm') hshort⟩
  by_cases h4 : t ≤ 4
  · refine ⟨161/1000, coloring_profile_factor_direct_band (N:=4) (U:=4)
      (l:=211/100) (h:=2111/1000) (by decide) (by omega) h4 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h5 : t ≤ 5
  · refine ⟨268/1000, coloring_profile_factor_direct_band (N:=5) (U:=5)
      (l:=93/40) (h:=1163/500) (by decide) (by omega) h5 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h7 : t ≤ 7
  · refine ⟨298/1000, coloring_profile_factor_direct_band (N:=6) (U:=7)
      (l:=501/200) (h:=1331/500) (by decide) (by omega) h7 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h12 : t ≤ 12
  · refine ⟨354/1000, coloring_profile_factor_direct_band (N:=8) (U:=12)
      (l:=2799/1000) (h:=129/40) (by decide) (by omega) h12 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h44 : t ≤ 44
  · refine ⟨429/1000, coloring_profile_factor_direct_band (N:=13) (U:=44)
      (l:=3309/1000) (h:=4623/1000) (by decide) (by omega) h44 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  by_cases h255 : t ≤ 255
  · refine ⟨500/1000, coloring_profile_factor_direct_band (N:=45) (U:=255)
      (l:=2323/500) (h:=3241/500) (by decide) (by omega) h255 hp he hT hm hm'
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)⟩
  omega
