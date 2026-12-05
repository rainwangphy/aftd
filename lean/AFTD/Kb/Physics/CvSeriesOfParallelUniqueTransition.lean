import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvSeriesOfParallelTree
import AFTD.Kb.Physics.CvParallel

/-!
# cv_series_of_parallel_unique_transition

Topic: quantum_mechanics   Node: 837a6ad9d22a

Provenance: original. Related work: arXiv:2612.01750

For the nested series-of-parallel motif cv_series_of_parallel_tree, there exists a real number t_H with 0 < t_H < 1 such that cv_eval cv_series_of_parallel_tree t_H = t_H, cv_eval cv_series_of_parallel_tree t < t for all 0 < t < t_H, and cv_eval cv_series_of_parallel_tree t > t for all t_H < t < 1.
-/

private lemma cv_series_of_parallel_unique_transition_eval_closed_form (t : ℝ) :
    cv_eval cv_series_of_parallel_tree t = t^2 / (t^2 - t + 1)^2 := by
  have h : t + (1 - t) * (1 - t) = t^2 - t + 1 := by ring
  simp only [cv_eval, cv_series_of_parallel_tree, cv_parallel, max_self, h]
  field_simp

private lemma cv_series_of_parallel_unique_transition_key_identity (t : ℝ) :
    t^2 - t * (t^2 - t + 1)^2 = t * (1 - t) * (t^3 - t^2 + 2*t - 1) := by
  ring

private lemma cv_series_of_parallel_unique_transition_cubic_strictMono {a b : ℝ} (hab : a < b) :
    a^3 - a^2 + 2*a - 1 < b^3 - b^2 + 2*b - 1 := by
  have key : b^3 - b^2 + 2*b - 1 - (a^3 - a^2 + 2*a - 1)
      = (b - a) * (a^2 + a*b + b^2 - (a+b) + 2) := by ring
  have hQ : 0 < a^2 + a*b + b^2 - (a+b) + 2 := by
    nlinarith [sq_nonneg (a+b-1), sq_nonneg a, sq_nonneg b]
  have hba : 0 < b - a := by linarith
  have hpos : 0 < (b - a) * (a^2 + a*b + b^2 - (a+b) + 2) := mul_pos hba hQ
  linarith [key, hpos]

/-- The series-of-parallel motif has a unique interior fixed point with a sharp single-crossing transition. -/
theorem cv_series_of_parallel_unique_transition :
    ∃ t_H : ℝ, 0 < t_H ∧ t_H < 1 ∧ cv_eval cv_series_of_parallel_tree t_H = t_H ∧
      (∀ t : ℝ, 0 < t → t < t_H → cv_eval cv_series_of_parallel_tree t < t) ∧
      (∀ t : ℝ, t_H < t → t < 1 → t < cv_eval cv_series_of_parallel_tree t) := by
  obtain ⟨x, hx0, hx1, hxroot⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ x^3 - x^2 + 2*x - 1 = 0 := by
    have hcont : ContinuousOn (fun t : ℝ => t^3 - t^2 + 2*t - 1) (Set.Icc 0 1) := by fun_prop
    have hmem : (0:ℝ) ∈ Set.Ioo ((fun t : ℝ => t^3 - t^2 + 2*t - 1) 0)
        ((fun t : ℝ => t^3 - t^2 + 2*t - 1) 1) := by norm_num
    obtain ⟨y, hy, hfy⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 1 by norm_num) hcont hmem
    exact ⟨y, hy.1, hy.2, hfy⟩
  have hD := fun t : ℝ => show (0:ℝ) < t^2 - t + 1 by nlinarith [sq_nonneg (2*t - 1)]
  have hfix : cv_eval cv_series_of_parallel_tree x = x := by
    rw [cv_series_of_parallel_unique_transition_eval_closed_form,
      div_eq_iff (pow_ne_zero 2 (ne_of_gt (hD x)))]
    have key := cv_series_of_parallel_unique_transition_key_identity x
    rw [hxroot, mul_zero] at key
    linarith [key]
  refine ⟨x, hx0, hx1, hfix, ?_, ?_⟩
  · intro t ht0 htx
    have ht1 : t < 1 := lt_trans htx hx1
    have hPt : t^3 - t^2 + 2*t - 1 < 0 := by
      have := cv_series_of_parallel_unique_transition_cubic_strictMono htx
      linarith
    have hd : (0:ℝ) < t^2 - t + 1 := hD t
    rw [cv_series_of_parallel_unique_transition_eval_closed_form, div_lt_iff₀ (pow_pos hd 2)]
    have key := cv_series_of_parallel_unique_transition_key_identity t
    have hneg : t * (1 - t) * (t^3 - t^2 + 2*t - 1) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos ht0 (by linarith)) hPt
    linarith [key, hneg]
  · intro t hxt ht1
    have ht0 : 0 < t := lt_trans hx0 hxt
    have hPt : 0 < t^3 - t^2 + 2*t - 1 := by
      have := cv_series_of_parallel_unique_transition_cubic_strictMono hxt
      linarith
    have hd : (0:ℝ) < t^2 - t + 1 := hD t
    rw [cv_series_of_parallel_unique_transition_eval_closed_form, lt_div_iff₀ (pow_pos hd 2)]
    have key := cv_series_of_parallel_unique_transition_key_identity t
    have hpos : 0 < t * (1 - t) * (t^3 - t^2 + 2*t - 1) :=
      mul_pos (mul_pos ht0 (by linarith)) hPt
    linarith [key, hpos]
