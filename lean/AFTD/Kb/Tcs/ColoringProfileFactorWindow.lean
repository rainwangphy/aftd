import AFTD.Prelude

/-!
# coloring_profile_factor_window

Topic: information   Node: 827fb2046178

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For t≥4, z>0, cz<1, tcz>2 assume the integer core tests. Take 0<α<1 with tz≤2α and W≤t. If t(1+(x−W)/t)^t < x at both α and 2α, then tcz<W.
-/

namespace ColoringFactor

lemma above_two {t : ℕ} (ht : 4 ≤ t) {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) :
    21/10 < (t : ℝ)*(1-q+q^t) := by
  have ht' : (4 : ℝ) ≤ t := by exact_mod_cast ht
  by_cases h : 21/10 ≤ (t : ℝ)*(1-q)
  · linarith only [h,mul_pos (show 0 < (t : ℝ) by linarith) (pow_pos hq t)]
  let u := 1+(t : ℝ)/4*(q-1)
  have hu : 0 < u := by unfold u; linarith
  have hu1 : u ≤ 1 := by
    unfold u
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) t) (sub_nonpos.mpr hq1)]
  have hb : u ≤ q^((t : ℝ)/4) := by
    have h' := one_add_mul_self_le_rpow_one_add (show -1 ≤ q-1 by linarith)
      (show 1 ≤ (t : ℝ)/4 by linarith)
    rwa [show 1+(q-1)=q by ring] at h'
  have hq4 := pow_le_pow_left₀ hu.le hb 4
  rw [← Real.rpow_mul_natCast hq.le,show (t : ℝ)/4*(↑(4 : ℕ) : ℝ)=t by push_cast; ring,
    Real.rpow_natCast] at hq4
  have hpt : 21/10 < 4*(1-u)+4*u^4 := by
    linarith only [hu,hu1,mul_nonneg (sq_nonneg (u-63/100))
      (show 0 ≤ u^2+126/100*u+3*(63/100)^2 by positivity)]
  unfold u at hpt hq4
  linarith only [hpt,hq4,mul_le_mul_of_nonneg_right ht' (pow_nonneg hq.le t)]

lemma round {v α : ℝ} (hv : 0 < v) (hα : 0 < α) (hu : v ≤ 2*α) :
    ∃ j : ℕ, α ≤ j*v ∧ (j : ℝ)*v ≤ 2*α := by
  by_cases h : α ≤ v
  · exact ⟨1,by simpa using h,by simpa using hu⟩
  refine ⟨⌈α/v⌉₊,(div_le_iff₀ hv).mp (Nat.le_ceil _),?_⟩
  have h' := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ α/v by positivity)) hv
  rw [add_mul,div_mul_cancel₀ _ hv.ne',one_mul] at h'
  linarith

lemma chord {t : ℕ} {W u α : ℝ} (ht : 0 < (t : ℝ)) (hw : W ≤ (t : ℝ))
    (hα : 0 < α) (hl : α ≤ u) (hu : u ≤ 2*α)
    (ha : t*(1+(α-W)/t)^t < α) (hb : t*(1+(2*α-W)/t)^t < 2*α) :
    t*(1+(u-W)/t)^t < u := by
  let a := (2*α-u)/α
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hα.le
  have hb0 : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hα).mpr (by linarith))
  have he : a*α+(1-a)*(2*α) = u := by unfold a; field_simp; ring
  have hc : a*(1+(α-W)/t)+(1-a)*(1+(2*α-W)/t) = 1+(u-W)/t := by
    field_simp
    linarith only [he]
  have hn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 1+(x-W)/t := by
    have h1 : -1 ≤ (x-W)/t := (le_div_iff₀ ht).mpr (by linarith)
    linarith only [h1]
  have hcv := (convexOn_pow (𝕜 := ℝ) t).2 (Set.mem_Ici.mpr (hn _ hα.le))
    (Set.mem_Ici.mpr (hn (2*α) (by positivity))) ha0 hb0 (by ring)
  simp only [smul_eq_mul,hc] at hcv
  rcases ha0.eq_or_lt with h|h
  · rw [← h] at he
    rw [show u = 2*α by linarith only [he]]
    exact hb
  linarith only [he,mul_le_mul_of_nonneg_left hcv ht.le,mul_lt_mul_of_pos_left ha h,
    mul_le_mul_of_nonneg_left hb.le hb0]

end ColoringFactor

theorem coloring_profile_factor_window {t c : ℕ} {z α W : ℝ} (ht : 4 ≤ t)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 2 < (t : ℝ)*(c*z)) (hα : 0 < α) (hα' : α < 1) (hW : W ≤ t)
    (hu : (t : ℝ)*z ≤ 2*α)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t)
    (ha : t*(1+(α-W)/t)^t < α) (hb : t*(1+(2*α-W)/t)^t < 2*α) :
    (t : ℝ)*(c*z) < W := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  obtain ⟨j,hj,hj'⟩ := ColoringFactor.round (mul_pos ht0 hz) hα hu
  have hjc : j < c := by
    have hh : (j : ℝ) < c := lt_of_mul_lt_mul_right
      (show (j : ℝ)*(t*z) < (c : ℝ)*(t*z) by linarith only [hj',hα',hT]) (by positivity)
    exact_mod_cast hh
  by_contra! h
  have hq : 0 ≤ 1-((c : ℝ)-j)*z := by
    linarith only [hcz,show 0 ≤ (j : ℝ)*z by positivity]
  have hv : 1-((c : ℝ)-j)*z ≤ 1+(j*(t*z)-W)/t := by
    rw [← sub_le_iff_le_add',le_div_iff₀ ht0]
    linarith only [h]
  have h' := (hcore j hjc).trans (pow_le_pow_left₀ hq hv t)
  linarith only [ColoringFactor.chord ht0 hW hα hj hj' ha hb,mul_le_mul_of_nonneg_left h' ht0.le]
