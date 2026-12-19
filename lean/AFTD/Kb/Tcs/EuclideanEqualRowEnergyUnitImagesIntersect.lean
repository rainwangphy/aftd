import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.V

/-!
# euclidean_equal_row_energy_unit_images_intersect

Topic: quantum   Node: d3e3213da56c

Provenance: helper lemma. OP-3544, equal row energy case of qubit_four_ellipsoid_gap in arbitrary positive finite dimension.

For two real square matrices of the same positive size and equal total squared row norms, their images of the unit sphere intersect.
-/

set_option maxHeartbeats 1000000

namespace EllipsoidGap
variable {ι : Type} [Fintype ι] [Nonempty ι]
abbrev E (ι : Type) := EuclideanSpace ℝ ι

noncomputable def act (X : ι → E ι) : E ι →ₗ[ℝ] E ι where
  toFun u := WithLp.toLp 2 (fun i => inner ℝ (X i) u)
  map_add' u v := by
    ext i
    simp [inner_add_right]
  map_smul' t u := by
    ext i
    simp [inner_smul_right]

omit [Nonempty ι] in
@[simp] lemma act_apply (X : ι → E ι) (u : E ι) (i : ι) :
    act X u i = inner ℝ (X i) u := rfl

lemma one_side (X Y : ι → E ι) (h : ∑ i, ‖X i‖^2 ≤ ∑ i, ‖Y i‖^2) :
    ∃ u v : E ι, act X u = act Y v ∧ 0 < ‖u‖ ∧ ‖v‖ ≤ ‖u‖ := by
  classical
  by_cases hinj : Function.Injective (act X)
  · have surj := LinearMap.injective_iff_surjective.mp hinj
    obtain ⟨i,_,hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
    have hx : 0 < ‖X i‖ := by
      apply norm_pos_iff.mpr
      intro e
      obtain ⟨z,hz⟩ := surj (WithLp.toLp 2 (fun _ => (1:ℝ)))
      have := congrArg (fun a : E ι => a i) hz
      simp [e] at this
    have hxy : ‖X i‖ ≤ ‖Y i‖ := le_of_sq_le_sq hi (norm_nonneg _)
    obtain ⟨u,hu⟩ := surj (act Y (Y i))
    have ht := congrArg (fun a : E ι => a i) hu
    simp only [act_apply,real_inner_self_eq_norm_sq] at ht
    have hv : ‖Y i‖ ≤ ‖u‖ := by
      apply le_of_mul_le_mul_left _ (hx.trans_le hxy)
      calc
        ‖Y i‖ * ‖Y i‖ = inner ℝ (X i) u := by rw [ht,pow_two]
        _ ≤ ‖X i‖ * ‖u‖ := (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact norm_inner_le_norm _ _)
        _ ≤ ‖Y i‖ * ‖u‖ := mul_le_mul_of_nonneg_right hxy (norm_nonneg _)
    exact ⟨u,Y i,hu,(hx.trans_le hxy).trans_le hv,hv⟩
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨x,y,e,ne⟩ := hinj
    exact ⟨x-y,0,by rw [map_sub,e,sub_self,map_zero],norm_pos_iff.mpr (sub_ne_zero.mpr ne),
      by rw [norm_zero]; exact norm_nonneg _⟩

lemma same_norm (X Y : ι → E ι) (h : ∑ i, ‖X i‖^2 = ∑ i, ‖Y i‖^2) :
    ∃ u v : E ι, act X u = act Y v ∧ 0 < ‖u‖ ∧ ‖v‖ = ‖u‖ := by
  obtain ⟨a,b,hab,ha,hab'⟩ := one_side X Y h.le
  obtain ⟨c,d,hcd,hc,hcd'⟩ := one_side Y X h.ge
  rcases hab'.eq_or_lt with he|hs
  · exact ⟨a,b,hab,ha,he⟩
  let U := fun t : ℝ => (1-t) • a + t • d
  let V := fun t : ℝ => (1-t) • b + t • c
  have hcont : Continuous (fun t : ℝ => ‖V t‖ - ‖U t‖) := by unfold U V; fun_prop
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (‖V 0‖ - ‖U 0‖) (‖V 1‖ - ‖U 1‖) from
      ⟨by simpa [U,V] using sub_nonpos.mpr hab',by simpa [U,V] using sub_nonneg.mpr hcd'⟩)
  have he : ‖V t‖ = ‖U t‖ := sub_eq_zero.mp ht'
  refine ⟨U t,V t,?_,?_,he⟩
  · unfold U V
    rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,hab,hcd]
  · by_contra! bad
    have hu : U t = 0 := norm_eq_zero.mp (le_antisymm bad (norm_nonneg _))
    have hv : V t = 0 := norm_eq_zero.mp (by rw [he,hu,norm_zero])
    have tx : t < 1 := lt_of_le_of_ne ht.2 (by
      intro e
      have : c = 0 := by simpa [V,e] using hv
      simp [this] at hc)
    have eu := congrArg norm (eq_neg_of_add_eq_zero_left (show (1-t) • a + t • d = 0 from hu))
    have ev := congrArg norm (eq_neg_of_add_eq_zero_left (show (1-t) • b + t • c = 0 from hv))
    simp only [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg ht.1,
      abs_of_pos (sub_pos.mpr tx)] at eu ev
    exact (mul_lt_mul_of_pos_left hs (sub_pos.mpr tx)).not_ge (by
      rw [eu,ev]
      exact mul_le_mul_of_nonneg_left hcd' ht.1)
end EllipsoidGap

theorem euclidean_equal_row_energy_unit_images_intersect {ι : Type} [Fintype ι] [Nonempty ι]
    (X Y : ι → EuclideanSpace ℝ ι) (h : ∑ i, ‖X i‖^2 = ∑ i, ‖Y i‖^2) :
    ∃ u v : EuclideanSpace ℝ ι, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
      ∀ i, inner ℝ (X i) u = inner ℝ (Y i) v := by
  obtain ⟨a,b,hab,ha,he⟩ := EllipsoidGap.same_norm X Y h
  refine ⟨‖a‖⁻¹ • a,‖a‖⁻¹ • b,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),inv_mul_cancel₀ ha.ne']
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),he,inv_mul_cancel₀ ha.ne']
  · intro i
    rw [inner_smul_right,inner_smul_right]
    exact congrArg (fun z : EuclideanSpace ℝ ι => ‖a‖⁻¹ * z i) hab
