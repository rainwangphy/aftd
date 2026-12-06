import AFTD.Prelude
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpLargeSchmidt
import AFTD.Kb.Physics.DvSpParallel
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Tcs.C

/-!
# dv_sp_bridge_count_zero_saturates

Topic: quantum_mechanics   Node: e8607c54978e

Provenance: helper lemma. step towards dv_sp_hierarchical_phase_classification

If a tree has no terminal bridge, then dv_sp_concurrence_eval H equals 1 identically on a tail [σ,1] with σ<1.
-/

open Set Filter SeriesParallelTree
namespace DvSaturateWork

theorem eval_continuous (H : SeriesParallelTree) : Continuous (dv_sp_concurrence_eval H) := by
  induction H with
  | leaf =>
    change Continuous (fun x : ℝ => x)
    exact continuous_id
  | series A B ihA ihB =>
    change Continuous (fun t => dv_sp_concurrence_eval A t * dv_sp_concurrence_eval B t)
    exact ihA.mul ihB
  | parallel A B ihA ihB =>
    change Continuous (fun t => dv_sp_parallel (dv_sp_concurrence_eval A t) (dv_sp_concurrence_eval B t))
    unfold dv_sp_parallel dv_sp_large_schmidt
    fun_prop

theorem eval_one (H : SeriesParallelTree) : dv_sp_concurrence_eval H 1 = 1 := by
  induction H with
  | leaf => rfl
  | series A B ihA ihB => simpa [dv_sp_concurrence_eval,ihA,ihB]
  | parallel A B ihA ihB => norm_num [dv_sp_concurrence_eval, ihA, ihB, dv_sp_parallel, dv_sp_large_schmidt]

theorem parallel_tail (A B : SeriesParallelTree) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ c ∈ Icc σ 1, dv_sp_concurrence_eval (.parallel A B) c = 1 := by
  let f : ℝ → ℝ := fun c => dv_sp_large_schmidt (dv_sp_concurrence_eval A c) *
    dv_sp_large_schmidt (dv_sp_concurrence_eval B c)
  have hcont : Continuous f := by
    have ha := eval_continuous A
    have hb := eval_continuous B
    dsimp [f, dv_sp_large_schmidt]
    fun_prop
  have hf1 : f 1 = (1/4:ℝ) := by
    simp [f, eval_one, dv_sp_large_schmidt]
    norm_num
  have hevent : ∀ᶠ c in nhds (1:ℝ), f c < 1/2 := by
    have hopen : IsOpen (f ⁻¹' Iio (1/2:ℝ)) := isOpen_Iio.preimage hcont
    apply hopen.mem_nhds
    change f 1 < 1/2
    rw [hf1]
    norm_num
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp hevent
  let σ := max 0 (1-δ/2)
  have hσ0 : 0 ≤ σ := le_max_left ..
  have hσ1 : σ < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨σ,hσ0,hσ1,?_⟩
  intro c hc
  have hcnear : |c-1| < δ := by
    have hmin : 1-δ/2 ≤ c := le_trans (le_max_right ..) hc.1
    rw [abs_of_nonpos (by linarith [hc.2] : c-1 ≤ 0)]
    linarith
  have hsmall : f c < 1/2 := hnear (by simpa [Real.dist_eq] using hcnear)
  have hp : max (1/2:ℝ) (f c) = 1/2 := max_eq_left hsmall.le
  change dv_sp_parallel (dv_sp_concurrence_eval A c) (dv_sp_concurrence_eval B c) = 1
  unfold dv_sp_parallel
  change 2*Real.sqrt ((max (1/2:ℝ) (f c))*(1-max (1/2:ℝ) (f c))) = 1
  rw [hp]
  norm_num

theorem saturates (H : SeriesParallelTree) (h : sp_tree_terminal_bridge_count H = 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ c ∈ Icc σ 1, dv_sp_concurrence_eval H c = 1 := by
  induction H with
  | leaf => simp [sp_tree_terminal_bridge_count] at h
  | series A B ihA ihB =>
    have hsum : sp_tree_terminal_bridge_count A + sp_tree_terminal_bridge_count B = 0 := h
    have ha : sp_tree_terminal_bridge_count A = 0 := by omega
    have hb : sp_tree_terminal_bridge_count B = 0 := by omega
    obtain ⟨sa,ha0,ha1,haS⟩ := ihA ha
    obtain ⟨sb,hb0,hb1,hbS⟩ := ihB hb
    refine ⟨max sa sb, le_trans ha0 (le_max_left ..), max_lt ha1 hb1, ?_⟩
    intro c hc
    have hca : c ∈ Icc sa 1 := ⟨le_trans (le_max_left ..) hc.1,hc.2⟩
    have hcb : c ∈ Icc sb 1 := ⟨le_trans (le_max_right ..) hc.1,hc.2⟩
    change dv_sp_concurrence_eval A c * dv_sp_concurrence_eval B c = 1
    rw [haS c hca,hbS c hcb]
    norm_num
  | parallel A B _ _ => exact parallel_tail A B

end DvSaturateWork

/-- Zero terminal bridges make dv_sp_concurrence_eval eventually constant 1 near 1. -/
theorem dv_sp_bridge_count_zero_saturates (H : SeriesParallelTree) (h : sp_tree_terminal_bridge_count H = 0) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ < 1 ∧ ∀ c ∈ Set.Icc σ 1, dv_sp_concurrence_eval H c = 1 := by
  exact DvSaturateWork.saturates H h
