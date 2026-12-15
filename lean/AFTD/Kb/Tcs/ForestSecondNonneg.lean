import AFTD.Prelude
import AFTD.Kb.Tcs.ForestLocalTestPath
import AFTD.Kb.Tcs.ForestRankAffine
import AFTD.Kb.Tcs.ForestDifferenceRules
import AFTD.Kb.Tcs.ForestLocalTest

/-!
# forest_second_nonneg

Topic: combinatorics   Node: 91d7172d70f8

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Shear one vector by the other until the two first differences of G have the same sign, or both vanish. A linear combination with opposite weights then kills the linear coefficient of G.

If forest_local_test F G H, then for every v,w the mixed second difference Dᵥ D_w F at zero is nonnegative.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_difference_quadratic (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (hf : forest_rank_affine f) (X : Matrix (Fin 4) (Fin 4) ℝ)
    (u v : Fin 4 → ℝ) (t : ℝ) :
    forest_difference (t • u) f X = t^2 * forest_difference u f X ∧
    forest_difference (u+t • v) f X + forest_difference (u+(-t) • v) f X =
      2*forest_difference u f X + 2*t^2 * forest_difference v f X := by
  obtain ⟨L,hL⟩ := hf X
  have he (w) : forest_difference w f X = L (forest_square w) := by simp [forest_difference,forest_square,hL]
  have hs : forest_square (t • u) = t^2 • forest_square u := by
    ext i j
    simp [forest_square,vecMulVec_apply]
    ring
  have ha : forest_square (u+t • v) + forest_square (u+(-t) • v) =
      (2:ℝ) • forest_square u + (2*t^2) • forest_square v := by
    ext i j
    simp [forest_square,vecMulVec_apply]
    ring
  simp only [he,hs,map_smul,smul_eq_mul,← map_add,ha]
  simp only [map_add,map_smul,smul_eq_mul,and_self]

theorem forest_quadratic_shear {G : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (hg : forest_rank_affine G)
    (v w : Fin 4 → ℝ) (h : forest_difference v G 0 ≠ 0) :
    ∃ t : ℝ, 0 < forest_difference v G 0 * forest_difference (w+t • v) G 0 := by
  let x := forest_difference v G 0
  let y := forest_difference w G 0
  let t := y/x-1/2
  have hx : x ≠ 0 := h
  have he : 0 < x*(2*y+2*t^2*x) := by
    have heq : x*(2*y+2*t^2*x) = 2*y^2 + x^2/2 := by
      unfold t
      field_simp
      ring
    rw [heq]
    nlinarith [sq_nonneg y,sq_pos_of_ne_zero hx]
  have ht := (forest_difference_quadratic G hg 0 w v t).2
  change 0 < forest_difference v G 0 * (2*forest_difference w G 0+2*t^2*forest_difference v G 0) at he
  rw [← ht,mul_add] at he
  by_cases hc : 0 < forest_difference v G 0 * forest_difference (w+t • v) G 0
  · exact ⟨t,hc⟩
  exact ⟨-t,by linarith⟩

theorem forest_second_nonneg {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (v w : Fin 4 → ℝ) : 0 ≤ forest_difference v (forest_difference w F) 0 := by
  have aux (u z : Fin 4 → ℝ) (a b : ℝ)
      (hl : a*forest_difference u G 0+b*forest_difference z G 0 = 0) :
      a*b*forest_difference u (forest_difference z F) 0 ≤ 0 := by
    simpa using ((forest_local_test_path h u z z a b 0).2 (by simpa using hl)).1
  have one (u z : Fin 4 → ℝ) (hu : forest_difference u G 0 ≠ 0) : 0 ≤ forest_difference z (forest_difference u F) 0 := by
    obtain ⟨t,ht⟩ := forest_quadratic_shear h.2.1 u z hu
    have hh := aux (z+t • u) u (forest_difference u G 0) (-forest_difference (z+t • u) G 0) (by ring)
    rw [(forest_difference_rules F h.1 u).2.2.2 z t,mul_neg,neg_mul,neg_nonpos] at hh
    exact nonneg_of_mul_nonneg_right hh ht
  by_cases hw : forest_difference w G 0 = 0
  · by_cases hv : forest_difference v G 0 = 0
    · simpa using aux v w (-1) 1 (by simp [hv,hw])
    rw [(forest_difference_rules F h.1 v).2.2.1 w]
    exact one v w hv
  exact one w v hw
