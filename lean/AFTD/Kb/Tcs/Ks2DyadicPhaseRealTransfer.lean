import AFTD.Prelude
import AFTD.Kb.Tcs.Ks2DistinctPhaseTwist
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2InstanceVector
import AFTD.Kb.Tcs.Ks2LiftDistinctOuters

/-!
# ks2_dyadic_phase_real_transfer

Topic: np_completeness   Node: c01f199e18e7

Provenance: helper lemma. Explicit dyadic phase transformation for the distinct-vector question, arXiv:2611.27740, Section 4. Exact binary coding and polynomial-time TM2 implementation.

For every finite list of nonzero real-valued scaled Gaussian-rational vectors, twist vector number i by the rational unit phase with parameter 2^(i+2). The new vectors are pairwise distinct and the entire ordered list of rank-one outer products is identical to the original list. Nonzero real inputs on the same complex line are separated because the phases have distinct real parts in the positive quadrant.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator
def ks2_dyadic_label (i : ℕ) : ℕ := 2^(i+2)

theorem ks2_dyadic_label_ge (i : ℕ) : 3 ≤ ks2_dyadic_label i := by
  unfold ks2_dyadic_label
  calc
    3 ≤ 2^2 := by decide
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem ks2_dyadic_label_injective : Function.Injective ks2_dyadic_label := by
  intro i j h
  have hh := Nat.pow_right_injective (by decide : 2 ≤ 2) h
  omega

def ks2_dyadic_phase_list (vs : List (ℚ × List (ℚ × ℚ))) : List (ℚ × List (ℚ × ℚ)) :=
  vs.mapIdx (fun i p => ks2_twist (ks2_dyadic_label i) p)

theorem ks2_real_phase_label_unique (k l : ℕ) (hk : 3 ≤ k) (hl : 3 ≤ l)
    (x y : ℂ) (hx : x.im = 0) (hy : y.im = 0) (hn : x ≠ 0)
    (he : ks2_phase k * x = ks2_phase l * y) : k = l := by
  have hnorm (m : ℕ) : ‖ks2_phase m‖ = 1 := by
    have h := congrArg norm (ks2_phase_norm m)
    simp only [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (ks2_phase m)]
  have hr (m : ℕ) : (ks2_phase m).re = (ks2_rotation_cos m : ℝ) := by
    change (((ks2_rotation_cos m : ℚ):ℂ) + ((ks2_rotation_sin m : ℚ):ℂ)*Complex.I).re = _
    simp only [Complex.add_re,Complex.mul_I_re,Complex.ratCast_re,Complex.ratCast_im,neg_zero,add_zero]
  have hnx : ‖x‖ = ‖y‖ := by
    simpa only [norm_mul, hnorm, one_mul] using congrArg norm he
  have hxy : |x.re| = |y.re| := by
    have h1 : (x.re : ℂ) = x := Complex.ext (by simp) (by simpa using hx.symm)
    have h2 : (y.re : ℂ) = y := Complex.ext (by simp) (by simpa using hy.symm)
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      ((congrArg norm h1).trans (hnx.trans (congrArg norm h2).symm))
  have hre := congrArg Complex.re he
  simp only [Complex.mul_re, hr, hx, hy, mul_zero, sub_zero] at hre
  have ha := congrArg abs hre
  have hck : (0:ℝ) ≤ ks2_rotation_cos k := by
    exact_mod_cast (show (0:ℚ) ≤ ks2_rotation_cos k by linarith [(ks2_rotation_cos_range k hk).1])
  have hcl : (0:ℝ) ≤ ks2_rotation_cos l := by
    exact_mod_cast (show (0:ℚ) ≤ ks2_rotation_cos l by linarith [(ks2_rotation_cos_range l hl).1])
  rw [abs_mul, abs_mul, abs_of_nonneg hck, abs_of_nonneg hcl, ← hxy] at ha
  have hne : |x.re| ≠ 0 := by
    intro h
    exact hn (Complex.ext (by simpa using abs_eq_zero.mp h) (by simpa using hx))
  exact ks2_rotation_cos_injective (by exact_mod_cast mul_right_cancel₀ hne ha)

theorem ks2_dyadic_phase_real_transfer (d : ℕ) (vs : List (ℚ × List (ℚ × ℚ)))
    (hn : ∀ p ∈ vs, ks2_instance_vector d p ≠ 0)
    (hr : ∀ p ∈ vs, ∀ j, (ks2_instance_vector d p j).im = 0) :
    (ks2_dyadic_phase_list vs).map (ks2_instance_outer d) = vs.map (ks2_instance_outer d) ∧
    ((ks2_dyadic_phase_list vs).map (ks2_instance_vector d)).Nodup := by
  constructor
  · apply List.ext_getElem
    · simp [ks2_dyadic_phase_list]
    · intro i hi hj
      simp [ks2_dyadic_phase_list, ks2_twist_outer]
  · rw [List.nodup_iff_injective_getElem]
    intro i j hh
    have hi : i.val < vs.length := by simpa [ks2_dyadic_phase_list] using i.isLt
    have hj : j.val < vs.length := by simpa [ks2_dyadic_phase_list] using j.isLt
    have h1 : vs[i.val] ∈ vs := List.getElem_mem _
    have h2 : vs[j.val] ∈ vs := List.getElem_mem _
    obtain ⟨t, ht⟩ := Function.ne_iff.mp (hn _ h1)
    change ((ks2_dyadic_phase_list vs).map (ks2_instance_vector d))[i.val] =
      ((ks2_dyadic_phase_list vs).map (ks2_instance_vector d))[j.val] at hh
    simp only [List.getElem_map, ks2_dyadic_phase_list, List.getElem_mapIdx, ks2_twist_vector] at hh
    have hv := congrFun hh t
    simp only [List.getElem_map, ks2_dyadic_phase_list, List.getElem_mapIdx,
      ks2_twist_vector, Pi.smul_apply, smul_eq_mul] at hv
    exact Fin.ext (ks2_dyadic_label_injective (ks2_real_phase_label_unique _ _
      (ks2_dyadic_label_ge i.val) (ks2_dyadic_label_ge j.val) _ _ (hr _ h1 t) (hr _ h2 t) ht hv))
