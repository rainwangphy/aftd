import AFTD.Prelude
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.CvEval
import AFTD.Kb.Physics.CvDiamondTree
import AFTD.Kb.Physics.CvParallel

/-!
# cv_diamond_motif_unique_transition

Topic: quantum_mechanics   Node: 07e6ce0a6b2e

Provenance: formalization of a published result. Source: arXiv:2612.01750, Example 4.29

For the diamond series-parallel motif cv_diamond_tree, there exists a real number t_H with 0 < t_H < 1 such that cv_eval cv_diamond_tree t_H = t_H, cv_eval cv_diamond_tree t < t for all 0 < t < t_H, and cv_eval cv_diamond_tree t > t for all t_H < t < 1.
-/

/-- The diamond motif evaluated at `t` is `t² / (t² + (1-t²)²)`. -/
private lemma cv_diamond_motif_unique_transition_eval_eq (t : ℝ) :
    cv_eval cv_diamond_tree t = t ^ 2 / (t ^ 2 + (1 - t ^ 2) * (1 - t ^ 2)) := by
  simp only [cv_diamond_tree, cv_eval.eq_def, cv_parallel, max_self, pow_two]

/-- The denominator `t² + (1-t²)²` is positive for `t > 0`. -/
private lemma cv_diamond_motif_unique_transition_denom_pos (t : ℝ) (ht : 0 < t) :
    0 < t ^ 2 + (1 - t ^ 2) * (1 - t ^ 2) := by
  have h1 : 0 < t ^ 2 := by positivity
  have h2 : 0 ≤ (1 - t ^ 2) * (1 - t ^ 2) := mul_self_nonneg _
  linarith

/-- Key sign identity: `cv_eval t - t = t(1-t)(t³+t²-1) / (t² + (1-t²)²)`. -/
private lemma cv_diamond_motif_unique_transition_sub_eq (t : ℝ) (ht : 0 < t) :
    cv_eval cv_diamond_tree t - t =
      t * (1 - t) * (t ^ 3 + t ^ 2 - 1) / (t ^ 2 + (1 - t ^ 2) * (1 - t ^ 2)) := by
  have hD := cv_diamond_motif_unique_transition_denom_pos t ht
  rw [cv_diamond_motif_unique_transition_eval_eq]
  field_simp
  ring

/-- `t ↦ t³ + t² - 1` is strictly increasing on the positive reals. -/
private lemma cv_diamond_motif_unique_transition_h_strictMonoOn :
    StrictMonoOn (fun t : ℝ => t ^ 3 + t ^ 2 - 1) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha0 : 0 < a := ha
  have h1 : a ^ 2 < b ^ 2 := by nlinarith
  have h2 : a ^ 3 < b ^ 3 := by nlinarith
  show a ^ 3 + a ^ 2 - 1 < b ^ 3 + b ^ 2 - 1
  linarith

/-- The diamond series-parallel motif has a unique interior fixed point with a sharp single-crossing transition. -/
theorem cv_diamond_motif_unique_transition :
    ∃ t_H : ℝ, 0 < t_H ∧ t_H < 1 ∧ cv_eval cv_diamond_tree t_H = t_H ∧
      (∀ t : ℝ, 0 < t → t < t_H → cv_eval cv_diamond_tree t < t) ∧
      (∀ t : ℝ, t_H < t → t < 1 → t < cv_eval cv_diamond_tree t) := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ 3 + t ^ 2 - 1) (Set.Icc (0:ℝ) 1) := by fun_prop
  have hmem : (0:ℝ) ∈ Set.Icc ((fun t : ℝ => t ^ 3 + t ^ 2 - 1) 0)
      ((fun t : ℝ => t ^ 3 + t ^ 2 - 1) 1) := by
    constructor <;> norm_num
  obtain ⟨t_H, htH_mem, htH_root⟩ :=
    intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hcont hmem
  have htH_root' : t_H ^ 3 + t_H ^ 2 - 1 = 0 := htH_root
  have htH_ne_zero : t_H ≠ 0 := by
    intro h; rw [h] at htH_root'; norm_num at htH_root'
  have htH_ne_one : t_H ≠ 1 := by
    intro h; rw [h] at htH_root'; norm_num at htH_root'
  have htH_pos : 0 < t_H := lt_of_le_of_ne htH_mem.1 (Ne.symm htH_ne_zero)
  have htH_lt_one : t_H < 1 := lt_of_le_of_ne htH_mem.2 htH_ne_one
  refine ⟨t_H, htH_pos, htH_lt_one, ?_, ?_, ?_⟩
  · have h := cv_diamond_motif_unique_transition_sub_eq t_H htH_pos
    rw [htH_root'] at h
    simp at h
    linarith
  · intro t ht0 htlt
    have hlt : t ^ 3 + t ^ 2 - 1 < t_H ^ 3 + t_H ^ 2 - 1 :=
      cv_diamond_motif_unique_transition_h_strictMonoOn ht0 htH_pos htlt
    rw [htH_root'] at hlt
    have hD := cv_diamond_motif_unique_transition_denom_pos t ht0
    have h := cv_diamond_motif_unique_transition_sub_eq t ht0
    have hpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have hneg : t * (1 - t) * (t ^ 3 + t ^ 2 - 1) < 0 :=
      mul_neg_of_pos_of_neg hpos hlt
    have : cv_eval cv_diamond_tree t - t < 0 := by
      rw [h]
      exact div_neg_of_neg_of_pos hneg hD
    linarith
  · intro t htgt htlt
    have ht0 : 0 < t := lt_trans htH_pos htgt
    have hlt : t_H ^ 3 + t_H ^ 2 - 1 < t ^ 3 + t ^ 2 - 1 :=
      cv_diamond_motif_unique_transition_h_strictMonoOn htH_pos ht0 htgt
    rw [htH_root'] at hlt
    have hD := cv_diamond_motif_unique_transition_denom_pos t ht0
    have h := cv_diamond_motif_unique_transition_sub_eq t ht0
    have hpos : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
    have hpos' : 0 < t * (1 - t) * (t ^ 3 + t ^ 2 - 1) :=
      mul_pos hpos hlt
    have : 0 < cv_eval cv_diamond_tree t - t := by
      rw [h]
      exact div_pos hpos' hD
    linarith
