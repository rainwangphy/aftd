import AFTD.Prelude
import AFTD.Tactic.NumBounds
import AFTD.Kb.Tcs.ColoringProfileFactorInterval
import AFTD.Kb.Tcs.ColoringProfileFactorWindow
import AFTD.Kb.Tcs.ColoringProfileFactorBand
import AFTD.Kb.Tcs.ColoringProfileFactorFull

/-!
# coloring_profile_factor_slope_exists

Topic: information   Node: d3afb96c5e5c

Provenance: helper lemma. Harmonic row factors and effective incidence mass toward OP-3937, arXiv:2612.27023, Conjecture VII.14.

For 4≤t<256, z>0, cz<1, tcz>21/10 and tz<(51/50)(1−cz+z), the integer core inequalities ensure that a factor slope exists at t,cz.
-/

namespace ColoringFactor

lemma choose4 {c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : c*z < 1)
    (hT : 21/10 < (4 : ℝ)*(c*z)) (hu : (4 : ℝ)*z < 51/50*(1-c*z+z))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^4) :
    ∃ k : ℝ, coloring_profile_factor_slope 4 (c*z) k := by
  have hw := coloring_profile_factor_window (t := 4) (by decide) hz hcz (by norm_num at hT ⊢; linarith only [hT])
    (by norm_num : (0 : ℝ) < 9/20) (by norm_num) (W := (43/20)) (by norm_num)
    (by norm_num at hT hu ⊢; linarith only [hT,hu,hcz,hz]) hcore (by norm_num) (by norm_num)
  refine coloring_profile_factor_band (N := 4) (δ := (13/20)) (A := (411/50)) (by norm_num)
    (by norm_num) hT hw.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

lemma choose5 {c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : c*z < 1)
    (hT : 21/10 < (5 : ℝ)*(c*z)) (hu : (5 : ℝ)*z < 51/50*(1-c*z+z))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^5) :
    ∃ k : ℝ, coloring_profile_factor_slope 5 (c*z) k := by
  have hw := coloring_profile_factor_window (t := 5) (by decide) hz hcz (by norm_num at hT ⊢; linarith only [hT])
    (by norm_num : (0 : ℝ) < 2/3) (by norm_num) (W := (5/2)) (by norm_num)
    (by norm_num at hT hu ⊢; linarith only [hT,hu,hcz,hz]) hcore (by norm_num) (by norm_num)
  refine coloring_profile_factor_band (N := 5) (δ := (13/20)) (A := (311/50)) (by norm_num)
    (by norm_num) hT hw.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

lemma choose6 {c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : c*z < 1)
    (hT : 21/10 < (6 : ℝ)*(c*z)) (hu : (6 : ℝ)*z < 51/50*(1-c*z+z))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^6) :
    ∃ k : ℝ, coloring_profile_factor_slope 6 (c*z) k := by
  have hw := coloring_profile_factor_window (t := 6) (by decide) hz hcz (by norm_num at hT ⊢; linarith only [hT])
    (by norm_num : (0 : ℝ) < 2/3) (by norm_num) (W := (267/100)) (by norm_num)
    (by norm_num at hT hu ⊢; linarith only [hT,hu,hcz,hz]) hcore (by norm_num) (by norm_num)
  refine coloring_profile_factor_band (N := 6) (δ := (13/20)) (A := (131/25)) (by norm_num)
    (by norm_num) hT hw.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

lemma choose7 {c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : c*z < 1)
    (hT : 21/10 < (7 : ℝ)*(c*z)) (hu : (7 : ℝ)*z < 51/50*(1-c*z+z))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^7) :
    ∃ k : ℝ, coloring_profile_factor_slope 7 (c*z) k := by
  have hw := coloring_profile_factor_window (t := 7) (by decide) hz hcz (by norm_num at hT ⊢; linarith only [hT])
    (by norm_num : (0 : ℝ) < 2/3) (by norm_num) (W := (281/100)) (by norm_num)
    (by norm_num at hT hu ⊢; linarith only [hT,hu,hcz,hz]) hcore (by norm_num) (by norm_num)
  refine coloring_profile_factor_band (N := 7) (δ := (13/20)) (A := (91/20)) (by norm_num)
    (by norm_num) hT hw.le ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num

lemma unit {t c : ℕ} {z : ℝ} (hz : 0 < z) (hu : (t : ℝ)*z < 51/50*(1-c*z+z))
    (hT : 21/10 < (t : ℝ)*(c*z)) : (t : ℝ)*z ≤ 51/50 := by
  have hc : 1 ≤ c := by
    by_contra! h
    rw [show c = 0 by omega] at hT
    norm_num at hT
  linarith only [hu,mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ c by exact_mod_cast hc) hz.le]

lemma choose8 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 8 ≤ t) (hr : t ≤ 9)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 8) (U := 9)
    (W := (327/100)) (δ := (13/20)) (A := (621/100)) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

lemma choose10 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 10 ≤ t) (hr : t ≤ 14)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 10) (U := 14)
    (W := (93/25)) (δ := (9/20)) (A := (149/25)) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

lemma choose15 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 15 ≤ t) (hr : t ≤ 27)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 15) (U := 27)
    (W := (437/100)) (δ := (1/4)) (A := (227/50)) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

lemma choose28 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 28 ≤ t) (hr : t ≤ 73)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 28) (U := 73)
    (W := (537/100)) (δ := (1/20)) (A := (39/50)) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

lemma choose74 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 74 ≤ t) (hr : t ≤ 170)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 74) (U := 170)
    (W := (621/100)) (δ := (1/20)) (A := 0) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

lemma choose171 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 171 ≤ t) (hr : t ≤ 249)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 171) (U := 249)
    (W := (659/100)) (δ := (1/20)) (A := 0) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

lemma choose250 {t c : ℕ} {z : ℝ} (ht : 4 ≤ t) (hl : 250 ≤ t) (hr : t ≤ 255)
    (hz : 0 < z) (hcz : c*z < 1) (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z ≤ 51/50)
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  refine coloring_profile_factor_interval ht hz hcz hT hu hcore (N := 250) (U := 255)
    (W := (331/50)) (δ := (2/25)) (A := 0) (by norm_num) (by exact_mod_cast hl)
    (by exact_mod_cast hr) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by num_ineq) (by num_ineq) (by norm_num) (by norm_num) (by num_ineq)

end ColoringFactor

theorem coloring_profile_factor_slope_exists {t : ℕ} (ht : 4 ≤ t) (ht' : t < 256)
    {c : ℕ} {z : ℝ}
    (hz : 0 < z) (hcz : c*z < 1)
    (hT : 21/10 < (t : ℝ)*(c*z)) (hu : (t : ℝ)*z < 51/50*(1-c*z+z))
    (hcore : ∀ x : ℕ, x < c → (x : ℝ)*z ≤ (1-((c : ℝ)-x)*z)^t) :
    ∃ k : ℝ, coloring_profile_factor_slope t (c*z) k := by
  by_cases h4 : t = 4
  · subst t; exact ColoringFactor.choose4 hz hcz hT hu hcore
  by_cases h5 : t = 5
  · subst t; exact ColoringFactor.choose5 hz hcz hT hu hcore
  by_cases h6 : t = 6
  · subst t; exact ColoringFactor.choose6 hz hcz hT hu hcore
  by_cases h7 : t = 7
  · subst t; exact ColoringFactor.choose7 hz hcz hT hu hcore
  have hu' := ColoringFactor.unit hz hu hT
  by_cases h9 : t ≤ 9
  · exact ColoringFactor.choose8 ht (by omega) h9 hz hcz hT hu' hcore
  by_cases h14 : t ≤ 14
  · exact ColoringFactor.choose10 ht (by omega) h14 hz hcz hT hu' hcore
  by_cases h27 : t ≤ 27
  · exact ColoringFactor.choose15 ht (by omega) h27 hz hcz hT hu' hcore
  by_cases h73 : t ≤ 73
  · exact ColoringFactor.choose28 ht (by omega) h73 hz hcz hT hu' hcore
  by_cases h170 : t ≤ 170
  · exact ColoringFactor.choose74 ht (by omega) h170 hz hcz hT hu' hcore
  by_cases h249 : t ≤ 249
  · exact ColoringFactor.choose171 ht (by omega) h249 hz hcz hT hu' hcore
  exact ColoringFactor.choose250 ht (by omega) (by omega) hz hcz hT hu' hcore
