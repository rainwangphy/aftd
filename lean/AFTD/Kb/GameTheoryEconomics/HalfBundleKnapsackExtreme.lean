import AFTD.Prelude

/-!
# half_bundle_knapsack_extreme

Topic: fair_division   Node: 04d5a54d08c4

Provenance: helper lemma. Helper in the OP-4146 campaign on sharp conditional half-bundle lotteries, IN-2954.

With a finite set of positive sizes and arbitrary real rewards, replace any fractional vector between zero and one of total size at most one by another with at least the same reward and at most one coordinate strictly between zero and one.
-/

open Finset
set_option maxHeartbeats 1300000

theorem half_bundle_knapsack_extreme
    {I : Type*} (R : Finset I) (h w x : I → ℝ)
    (hh : ∀ i ∈ R, 0 < h i) (hx : ∀ i ∈ R, 0 ≤ x i ∧ x i ≤ 1)
    (hc : (∑ i ∈ R, h i * x i) ≤ 1) :
    ∃ y : I → ℝ, (∀ i ∈ R, 0 ≤ y i ∧ y i ≤ 1) ∧
      (∑ i ∈ R, h i * y i) ≤ 1 ∧
      (∑ i ∈ R, w i * x i) ≤ (∑ i ∈ R, w i * y i) ∧
      (R.filter fun i => 0 < y i ∧ y i < 1).card ≤ 1 := by
  classical
  let active (q : I → ℝ) := R.filter fun i => 0 < q i ∧ q i < 1
  suffices aux : ∀ T : Finset I, ∀ q : I → ℝ, active q = T →
      (∀ i ∈ R, 0 ≤ q i ∧ q i ≤ 1) → (∑ i ∈ R, h i * q i) ≤ 1 →
      ∃ y : I → ℝ, (∀ i ∈ R, 0 ≤ y i ∧ y i ≤ 1) ∧
        (∑ i ∈ R, h i * y i) ≤ 1 ∧
        (∑ i ∈ R, w i * q i) ≤ (∑ i ∈ R, w i * y i) ∧
        (active y).card ≤ 1 from aux (active x) x rfl hx hc
  intro T
  refine Finset.strongInductionOn T ?_
  intro T ih q hT hq hb
  by_cases hsmall : (active q).card ≤ 1
  · exact ⟨q,hq,hb,le_rfl,hsmall⟩
  have pair : ∃ i ∈ active q, ∃ j ∈ active q, i ≠ j ∧ w j / h j ≤ w i / h i := by
    obtain ⟨a,ha,b,hb',hne⟩ := one_lt_card.mp (lt_of_not_ge hsmall)
    rcases le_total (w b / h b) (w a / h a) with h|h
    · exact ⟨a,ha,b,hb',hne,h⟩
    exact ⟨b,hb',a,ha,hne.symm,h⟩
  obtain ⟨i,hif,j,hjf,hij,hw⟩ := pair
  obtain ⟨hi,hi0,hi1⟩ := mem_filter.mp hif
  obtain ⟨hj,hj0,hj1⟩ := mem_filter.mp hjf
  have hhi := hh i hi
  have hhj := hh j hj
  let d := min ((1 - q i) * h i) (q j * h j)
  have hd : 0 ≤ d := le_min (mul_nonneg (sub_nonneg.mpr hi1.le) hhi.le)
    (mul_nonneg hj0.le hhj.le)
  let v (k : I) := q k + (if k = i then d / h i else 0) -
    (if k = j then d / h j else 0)
  have vi : v i = q i + d / h i := by simp [v,hij]
  have vj : v j = q j - d / h j := by simp [v,hij.symm]
  have other (k : I) (hi' : k ≠ i) (hj' : k ≠ j) : v k = q k := by
    simp [v,hi',hj']
  have hv (k) (hk : k ∈ R) : 0 ≤ v k ∧ v k ≤ 1 := by
    by_cases hi' : k = i
    · subst k
      rw [vi]
      refine ⟨add_nonneg hi0.le (div_nonneg hd hhi.le),?_⟩
      have hdi : d / h i ≤ 1 - q i := (div_le_iff₀ hhi).mpr (min_le_left _ _)
      linarith only [hdi]
    by_cases hj' : k = j
    · subst k
      rw [vj]
      exact ⟨sub_nonneg.mpr ((div_le_iff₀ hhj).mpr (min_le_right _ _)),
        (sub_le_self _ (div_nonneg hd hhj.le)).trans hj1.le⟩
    rw [other k hi' hj']
    exact hq k hk
  have change_sum (r : I → ℝ) :
      (∑ k ∈ R, r k * v k) =
        (∑ k ∈ R, r k * q k) + (r i / h i) * d - (r j / h j) * d := by
    simp only [v,mul_sub,mul_add,mul_ite,mul_zero,sum_sub_distrib,sum_add_distrib,
      sum_ite_eq',if_pos hi,if_pos hj]
    ring
  have hvb : (∑ k ∈ R, h k * v k) ≤ 1 := by
    rw [change_sum h,div_self hhi.ne',div_self hhj.ne',add_sub_cancel_right]
    exact hb
  have hvw : (∑ k ∈ R, w k * q k) ≤ ∑ k ∈ R, w k * v k := by
    rw [change_sum w]
    linarith only [mul_le_mul_of_nonneg_right hw hd]
  have decrease : active v ⊂ T := by
    rw [← hT]
    constructor
    · intro k hk
      by_cases hi' : k = i
      · exact hi'.symm ▸ hif
      by_cases hj' : k = j
      · exact hj'.symm ▸ hjf
      exact mem_filter.mpr ⟨(mem_filter.mp hk).1,by
        rw [← other k hi' hj']; exact (mem_filter.mp hk).2⟩
    intro hsub
    rcases le_total ((1 - q i) * h i) (q j * h j) with hle|hle
    · have h1 := (mem_filter.mp (hsub hif)).2.2
      rw [vi,show d = (1 - q i) * h i from min_eq_left hle,
        mul_div_cancel_right₀ _ hhi.ne'] at h1
      linarith only [h1]
    have h0 := (mem_filter.mp (hsub hjf)).2.1
    rw [vj,show d = q j * h j from min_eq_right hle,
      mul_div_cancel_right₀ _ hhj.ne'] at h0
    linarith only [h0]
  obtain ⟨y,hy,hyb,hyw,hyc⟩ := ih (active v) decrease v rfl hv hvb
  exact ⟨y,hy,hyb,hvw.trans hyw,hyc⟩
