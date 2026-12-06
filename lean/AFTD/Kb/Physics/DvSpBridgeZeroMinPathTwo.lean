import AFTD.Prelude
import AFTD.Kb.Physics.DvSpSmallInputQuadraticBound
import AFTD.Kb.Physics.DvSpBridgeCountZeroSaturates
import AFTD.Kb.Physics.DvSpBridgeZeroFixedPointUnique
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# dv_sp_bridge_zero_min_path_two

Topic: quantum_mechanics   Node: 7eb8f38ff675

Provenance: helper lemma. step towards dv_sp_hierarchical_phase_classification

If a tree has no terminal bridge and shortest terminal path length at least 2, then dv_sp_concurrence_eval H has exactly one interior fixed point r: it equals c at r, is below the diagonal on (0,r), and above it on (r,1).
-/

open Set
namespace DvThresholdWork

theorem crossing_exists (H : SeriesParallelTree) (h : sp_tree_terminal_bridge_count H = 0)
    (hd : 2 ≤ sp_tree_min_path_len H) :
    ∃ r ∈ Ioo (0:ℝ) 1, dv_sp_concurrence_eval H r = r ∧
      (∀ c ∈ Ioo 0 r, dv_sp_concurrence_eval H c < c) ∧
      (∀ c ∈ Ioo r 1, c < dv_sp_concurrence_eval H c) := by
  obtain ⟨K,hK,hbound⟩ := dv_sp_small_input_quadratic_bound H hd
  obtain ⟨σ,hσ0,hσ1,hσ⟩ := dv_sp_bridge_count_zero_saturates H h
  let u : ℝ := (σ+1)/2
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < 1 := by dsimp [u]; linarith
  have hσu : σ ≤ u := by dsimp [u]; linarith
  have hu : dv_sp_concurrence_eval H u = 1 := hσ u ⟨hσu,hu1.le⟩
  let x : ℝ := min (u/2) (1/(2*(K+1)))
  have hx0 : 0 < x := lt_min (by linarith) (by positivity)
  have hxu : x < u := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hx1 : x < 1 := lt_trans hxu hu1
  have hden : 0 < 2*(K+1) := by positivity
  have hratio : (1/(2*(K+1)))*(2*(K+1)) = (1:ℝ) := by field_simp
  have hmul := mul_le_mul_of_nonneg_right (min_le_right (u/2) (1/(2*(K+1)))) hden.le
  have hsmall : x*(2*(K+1)) ≤ 1 := by dsimp [x]; linarith [hmul,hratio]
  have hKx : K*x < 1 := by nlinarith [hsmall, mul_pos hK hx0]
  have hKx2 : K*x^2 < x := by nlinarith [mul_pos hx0 (sub_pos.mpr hKx)]
  have hneg : dv_sp_concurrence_eval H x - x < 0 := by
    have hh := hbound x ⟨hx0.le,hx1.le⟩
    linarith
  have hpos : 0 < dv_sp_concurrence_eval H u - u := by rw [hu]; linarith
  let g : ℝ → ℝ := fun t => dv_sp_concurrence_eval H t - t
  have hcont : ContinuousOn g (Icc x u) := by
    apply Continuous.continuousOn
    exact (DvSaturateWork.eval_continuous H).sub continuous_id
  have hmem : (0:ℝ) ∈ Icc (g x) (g u) := ⟨hneg.le,hpos.le⟩
  obtain ⟨r,hr,hrg⟩ := intermediate_value_Icc (le_of_lt hxu) hcont hmem
  have hr0 : 0 < r := lt_of_lt_of_le hx0 hr.1
  have hr1 : r < 1 := lt_of_le_of_lt hr.2 hu1
  have hfix : dv_sp_concurrence_eval H r = r := by dsimp [g] at hrg; linarith
  obtain ⟨hleft,hright⟩ := dv_sp_bridge_zero_fixed_point_unique H h r ⟨hr0,hr1⟩ hfix
  exact ⟨r,⟨hr0,hr1⟩,hfix,hleft,hright⟩

end DvThresholdWork

/-- The tricky phase: no bridge and shortest path ≥2 gives one interior fixed point with dv_sp_concurrence_eval H below the identity below it and above above it. -/
theorem dv_sp_bridge_zero_min_path_two (H : SeriesParallelTree) (h : sp_tree_terminal_bridge_count H = 0)
    (hd : 2 ≤ sp_tree_min_path_len H) :
    ∃ r ∈ Set.Ioo (0:ℝ) 1, dv_sp_concurrence_eval H r = r ∧
      (∀ c ∈ Set.Ioo 0 r, dv_sp_concurrence_eval H c < c) ∧
      (∀ c ∈ Set.Ioo r 1, c < dv_sp_concurrence_eval H c) := by
  exact DvThresholdWork.crossing_exists H h hd
