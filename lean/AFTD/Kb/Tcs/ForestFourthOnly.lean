import AFTD.Prelude
import AFTD.Kb.Tcs.ForestSecondZero
import AFTD.Kb.Tcs.ForestRankAffine
import AFTD.Kb.Tcs.ForestDifferenceRules
import AFTD.Kb.Tcs.ForestLocalTestPath
import AFTD.Kb.Tcs.ForestLocalTest

/-!
# forest_fourth_only

Topic: combinatorics   Node: e3cb3515f080

Provenance: helper lemma. Helper for the obstruction in OP-3677, arXiv:2612.21051, Sections 5, 6 and 8. Choose nonzero weights killing the linear term of G after a shear if necessary. The cubic bound forces the mixed third differences to vanish, so expanding in four increments leaves only the fourth term.

Assume forest_local_test F G H and all mixed second differences of F vanish at zero. Then evaluating F at d uuᵀ+a vvᵀ+b wwᵀ+c zzᵀ gives abcd times the mixed fourth difference D_u Dᵥ D_w D_z F at zero.
-/

open Finset Matrix Filter Topology
open scoped ComplexOrder Matrix
set_option maxHeartbeats 4800000
set_option maxRecDepth 4000

theorem forest_third_zero {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (h2 : ∀ v w, forest_difference v (forest_difference w F) 0 = 0)
    (v w z : Fin 4 → ℝ) : forest_difference v (forest_difference w (forest_difference z F)) 0 = 0 := by
  let L := fun u => forest_difference u G 0
  have hw (u y x : Fin 4 → ℝ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
      (he : a*L u+b*L y+L x = 0) : forest_difference u (forest_difference y (forest_difference x F)) 0 = 0 := by
    have ht := ((forest_local_test_path h u y x a b 1).2
      (by simpa only [one_mul] using he)).2 (by simp [h2])
    exact (mul_eq_zero.mp ht).resolve_left (by positivity)
  have hv (u y x : Fin 4 → ℝ) (hy : L y ≠ 0) :
      forest_difference u (forest_difference y (forest_difference x F)) 0 = 0 := by
    obtain ⟨t,ht⟩ := forest_quadratic_shear h.2.1 y u hy
    let s := u+t • y
    have hs : L s ≠ 0 := right_ne_zero_of_mul ht.ne'
    have hx : ∃ b : ℝ, b ≠ 0 ∧ b*L y + L x ≠ 0 := by
      by_cases h1 : 1*L y + L x = 0
      · exact ⟨-1,by norm_num,by intro h0; apply hy; linarith⟩
      exact ⟨1,one_ne_zero,h1⟩
    obtain ⟨b,hb,hh⟩ := hx
    have hg := hw s y x (-(b*L y+L x)/L s) b (div_ne_zero (neg_ne_zero.mpr hh) hs)
      hb (by rw [div_mul_cancel₀ _ hs]; ring)
    unfold s at hg
    rwa [(forest_difference_rules _ (forest_difference_rules _ h.1 x).1 y).2.2.2 u t] at hg
  by_cases hw' : L w = 0
  · by_cases hv' : L v = 0
    · by_cases hz' : L z = 0
      · exact hw v w z 1 1 one_ne_zero one_ne_zero (by simp [hv',hw',hz'])
      rw [(forest_difference_rules F h.1 w).2.2.1 z]
      exact hv v z w hz'
    rw [(forest_difference_rules _ (forest_difference_rules _ h.1 z).1 v).2.2.1 w]
    exact hv w v z hv'
  exact hv v w z hw'

theorem forest_fourth_only {F G H : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (h : forest_local_test F G H)
    (h2 : ∀ v w, forest_difference v (forest_difference w F) 0 = 0)
    (v w z u : Fin 4 → ℝ) (a b c d : ℝ) :
    F (d • forest_square u + a • forest_square v + b • forest_square w + c • forest_square z) =
      a*b*c*d*forest_difference u (forest_difference v (forest_difference w (forest_difference z F))) 0 := by
  have h3 := forest_third_zero h h2
  have hsu (f : Matrix (Fin 4) (Fin 4) ℝ → ℝ) (hf : forest_rank_affine f) :
      f (d • forest_square u) = f 0 + d * forest_difference u f 0 := by
    simpa only [zero_add] using (forest_difference_rules f hf u).2.1 0 d
  have hf := h.1
  have ha {f : Matrix (Fin 4) (Fin 4) ℝ → ℝ} (hf : forest_rank_affine f) (v : Fin 4 → ℝ) : forest_rank_affine (forest_difference v f) :=
    (forest_difference_rules _ hf v).1
  have he := forest_difference_expand F hf v w z a b c 1 (d • forest_square u)
  simp only [one_mul,one_pow] at he
  rw [he,hsu F hf,hsu _ (ha hf v),hsu _ (ha hf w),hsu _ (ha hf z),
    hsu _ (ha (ha hf w) v),hsu _ (ha (ha hf z) v),hsu _ (ha (ha hf z) w),
    hsu _ (ha (ha (ha hf z) w) v)]
  simp only [forest_difference_zero h,h2,h3,h.2.2.2.1]
  ring
