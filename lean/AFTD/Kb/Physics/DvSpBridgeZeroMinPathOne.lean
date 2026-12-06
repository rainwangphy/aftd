import AFTD.Prelude
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.DvSpBridgeZeroFixedPointUnique
import AFTD.Kb.Physics.DvSpParallelMonotoneInputs
import AFTD.Kb.Physics.DvSpLargeSchmidt
import AFTD.Kb.Physics.DvSpBridgeZeroPowerStrict
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpParallel

/-!
# dv_sp_bridge_zero_min_path_one

Topic: quantum_mechanics   Node: 7b3affd497cb

Provenance: helper lemma. step towards dv_sp_hierarchical_phase_classification

If a tree has no terminal bridge and shortest terminal path length 1, then c < dv_sp_concurrence_eval H c for every c in (0,1).
-/

open Set
namespace DvDirectCodex

theorem parallel_zero (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) : dv_sp_parallel a 0 = a := by
  have hl := DvTreeWork.schmidt_both a ha
  have hsq : a^2 = 4 * dv_sp_large_schmidt a * (1-dv_sp_large_schmidt a) := by
    unfold dv_sp_large_schmidt
    have h := Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith [ha.1,ha.2])
    nlinarith
  have hmax : max (1/2:ℝ) (dv_sp_large_schmidt a * dv_sp_large_schmidt 0) = dv_sp_large_schmidt a := by
    have hz : dv_sp_large_schmidt 0 = 1 := by norm_num [dv_sp_large_schmidt]
    rw [hz, mul_one, max_eq_right hl.1]
  have harg : 0 ≤ dv_sp_large_schmidt a * (1-dv_sp_large_schmidt a) := mul_nonneg (by linarith [hl.1]) (sub_nonneg.mpr hl.2)
  have hs := Real.sq_sqrt harg
  have hp : 0 ≤ 2 * Real.sqrt (dv_sp_large_schmidt a * (1-dv_sp_large_schmidt a)) := by positivity
  unfold dv_sp_parallel
  rw [hmax]
  change 2 * Real.sqrt (dv_sp_large_schmidt a * (1-dv_sp_large_schmidt a)) = a
  apply (sq_eq_sq₀ hp ha.1).mp
  nlinarith [hs, hsq]

theorem parallel_ge_left (a b : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) : a ≤ dv_sp_parallel a b := by
  have h := dv_sp_parallel_monotone_inputs a 0 a b ha (by norm_num) ha hb le_rfl hb.1
  simpa [parallel_zero a ha] using h

theorem path_pos (H : SeriesParallelTree) : 1 ≤ sp_tree_min_path_len H := by
  induction H with
  | leaf => norm_num [sp_tree_min_path_len]
  | series A B ihA ihB => simp only [sp_tree_min_path_len]; omega
  | parallel A B ihA ihB => simp only [sp_tree_min_path_len]; exact le_min ihA ihB

theorem weak (H : SeriesParallelTree) (hd : sp_tree_min_path_len H = 1)
    (c : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) : c ≤ dv_sp_concurrence_eval H c := by
  induction H with
  | leaf => exact le_rfl
  | series A B ihA ihB =>
    have ha := path_pos A
    have hb := path_pos B
    change sp_tree_min_path_len A + sp_tree_min_path_len B = 1 at hd
    omega
  | parallel A B ihA ihB =>
    change min (sp_tree_min_path_len A) (sp_tree_min_path_len B) = 1 at hd
    have ha := path_pos A
    have hb := path_pos B
    have hcase : sp_tree_min_path_len A = 1 ∨ sp_tree_min_path_len B = 1 := by omega
    have hA : dv_sp_concurrence_eval A c ∈ Icc (0:ℝ) 1 := ⟨(DvTreeWork.eval_unit A c hc).1.le,(DvTreeWork.eval_unit A c hc).2⟩
    have hB : dv_sp_concurrence_eval B c ∈ Icc (0:ℝ) 1 := ⟨(DvTreeWork.eval_unit B c hc).1.le,(DvTreeWork.eval_unit B c hc).2⟩
    change c ≤ dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c)
    rcases hcase with ha | hb
    · exact (ihA ha).trans (parallel_ge_left _ _ hA hB)
    · rw [DvTreeWork.parallel_comm]
      exact (ihB hb).trans (parallel_ge_left _ _ hB hA)

theorem strict_from_weak (H : SeriesParallelTree)
    (hb : sp_tree_terminal_bridge_count H = 0)
    (hweak : ∀ c ∈ Ioo (0:ℝ) 1, c ≤ dv_sp_concurrence_eval H c)
    (c : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) : c < dv_sp_concurrence_eval H c := by
  have hle := hweak c hc
  by_contra hn
  have heq : dv_sp_concurrence_eval H c = c := by linarith
  obtain ⟨hleft, _⟩ := dv_sp_bridge_zero_fixed_point_unique H hb c hc heq
  let x : ℝ := c / 2
  have hx : x ∈ Ioo (0:ℝ) c := by dsimp [x]; constructor <;> linarith [hc.1]
  have hx1 : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1, lt_trans hx.2 hc.2⟩
  have hgt := hleft x hx
  have hweak' := hweak x hx1
  linarith

end DvDirectCodex

/-- No terminal bridge and shortest path 1 put dv_sp_concurrence_eval H strictly above the identity on (0,1). -/
theorem dv_sp_bridge_zero_min_path_one (H : SeriesParallelTree) (h : sp_tree_terminal_bridge_count H = 0)
    (hd : sp_tree_min_path_len H = 1) :
    ∀ c ∈ Set.Ioo (0:ℝ) 1, c < dv_sp_concurrence_eval H c := by
  intro c hc
  exact DvDirectCodex.strict_from_weak H h (DvDirectCodex.weak H hd) c hc
