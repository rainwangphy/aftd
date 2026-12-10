import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace

/-!
# symmetric_power_stability_j_strict_anti_on

Topic: information   Node: 1a91875bf4a5

Provenance: helper lemma. arXiv:2612.13118 Lemma 6

For any parameter 0 < a < 1, the symmetric power stability function J_a(u) = ((1 + u) / 2)^a + ((1 - u) / 2)^a is strictly decreasing on [0, 1], with J_a(0) = 2^(1 - a) and J_a(1) = 1.
-/

/-- For 0 < a < 1, J_a is strictly decreasing on [0, 1] from 2^(1-a) to 1. -/
theorem symmetric_power_stability_j_strict_anti_on (a : ℝ) (ha : 0 < a) (ha1 : a < 1) :
    let j : ℝ → ℝ := fun u => ((1 + u) / 2) ^ a + ((1 - u) / 2) ^ a
    StrictAntiOn j (Set.Icc 0 1) ∧ j 0 = 2 ^ (1 - a) ∧ j 1 = 1 := by
  intro j
  refine ⟨?_, ?_, ?_⟩
  · apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · have hc1 : Continuous fun u : ℝ => (1 + u) / 2 := continuous_const.add continuous_id |>.div_const 2
      have hc2 : Continuous fun u : ℝ => (1 - u) / 2 := continuous_const.sub continuous_id |>.div_const 2
      have hc : Continuous j :=
        ((Real.continuous_rpow_const (le_of_lt ha)).comp hc1).add ((Real.continuous_rpow_const (le_of_lt ha)).comp hc2)
      exact hc.continuousOn
    · rw [interior_Icc]
      rintro u ⟨hu0, hu1⟩
      have h1 : (1 + u) / 2 ≠ 0 := by linarith
      have h2 : (1 - u) / 2 ≠ 0 := by linarith
      have hd1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) u := by
        have : (fun x : ℝ => (1 + x) / 2) = (fun x => (1 : ℝ) / 2 + x * (1 / 2)) := by ext; ring
        rw [this]
        simpa using ((hasDerivAt_id u).mul_const (1 / 2)).const_add (1 / 2)
      have hd2 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (- (1 / 2)) u := by
        have : (fun x : ℝ => (1 - x) / 2) = (fun x => (1 : ℝ) / 2 + x * (- (1 / 2))) := by ext; ring
        rw [this]
        simpa using ((hasDerivAt_id u).mul_const (- (1 / 2))).const_add (1 / 2)
      have hr1 : HasDerivAt (fun x => x ^ a) (a * ((1 + u) / 2) ^ (a - 1)) ((1 + u) / 2) :=
        Real.hasDerivAt_rpow_const (Or.inl h1)
      have hr2 : HasDerivAt (fun x => x ^ a) (a * ((1 - u) / 2) ^ (a - 1)) ((1 - u) / 2) :=
        Real.hasDerivAt_rpow_const (Or.inl h2)
      have hj : j = (fun x => ((1 + x) / 2) ^ a) + (fun x => ((1 - x) / 2) ^ a) := rfl
      have hderiv : HasDerivAt j (a * ((1 + u) / 2) ^ (a - 1) * (1 / 2) + a * ((1 - u) / 2) ^ (a - 1) * (- (1 / 2))) u := by
        rw [hj]
        exact (hr1.comp u hd1).add (hr2.comp u hd2)
      rw [hderiv.deriv]
      have hx : (0:ℝ) < (1 - u) / 2 := by linarith
      have hxy : (1 - u) / 2 < (1 + u) / 2 := by linarith
      have hz : a - 1 < 0 := by linarith
      have hr := Real.rpow_lt_rpow_of_neg hx hxy hz
      have hdiff : ((1 + u) / 2) ^ (a - 1) - ((1 - u) / 2) ^ (a - 1) < 0 := sub_neg.mpr hr
      have hpos : (0:ℝ) < a / 2 := by linarith
      have hprod := mul_neg_of_pos_of_neg hpos hdiff
      have hid : a * ((1 + u) / 2) ^ (a - 1) * (1 / 2) + a * ((1 - u) / 2) ^ (a - 1) * (- (1 / 2))
        = (a / 2) * (((1 + u) / 2) ^ (a - 1) - ((1 - u) / 2) ^ (a - 1)) := by ring
      rw [hid]
      exact hprod
  · dsimp [j]
    have h1 : (1 + (0:ℝ)) / 2 = 1 / 2 := by ring
    have h2 : (1 - (0:ℝ)) / 2 = 1 / 2 := by ring
    rw [h1, h2]
    have h3 : (1 / 2 : ℝ) ^ a + (1 / 2 : ℝ) ^ a = 2 * (1 / 2 : ℝ) ^ a := by ring
    rw [h3]
    rw [Real.div_rpow (by norm_num) (by norm_num)]
    rw [Real.one_rpow]
    have h4 : (2:ℝ) * (1 / 2 ^ a) = 2 ^ (1:ℝ) / 2 ^ a := by
      rw [Real.rpow_one]
      ring
    rw [h4]
    rw [← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  · dsimp [j]
    have h1 : (1 + (1:ℝ)) / 2 = 1 := by ring
    have h2 : (1 - (1:ℝ)) / 2 = 0 := by ring
    rw [h1, h2]
    rw [Real.one_rpow]
    rw [Real.zero_rpow (ne_of_gt ha)]
    ring
