import AFTD.Prelude
import AFTD.Kb.Physics.DvSpThresholdRangeSubsetImpliesInvariant
import AFTD.Kb.Physics.DvSpUniformInverseContraction
import AFTD.Kb.Physics.DvSpScheduledThresholdExists
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Tcs.F

/-!
# dv_sp_threshold_invariant_implies_range_subset

Topic: quantum_mechanics   Node: 7fe56332a2a8

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

Suppose the threshold function R satisfies the three dynamical clauses and every x in J admits some motif index i with the concurrence map of H i sending x into J. Then the range of R is all of J.
-/

namespace DvShear
open Set Filter Topology Real DvSpSchmidtLossWork DvSpParallelPowerWork
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
open DvTreeWork DvBridgeOneCodex DvSaturateWork
local notation "ev" => dv_sp_concurrence_eval
variable {ι : Type} [Finite ι] [Nonempty ι]
variable {H : ι → SeriesParallelTree} {l h : ℝ}

private theorem select_path (live : ∀ x∈Icc l h, ∃ i,ev (H i) x∈Icc l h)
    {x : ℝ} (hx : x∈Icc l h) : ∃ w,∀ n,run H w x n∈Icc l h:=by
  choose letter good using fun y : Icc l h=>live y y.property
  let F : Icc l h → Icc l h:=fun y=>⟨ev (H (letter y)) y,good y⟩
  let path : ℕ → Icc l h:=fun n=>F^[n] ⟨x,hx⟩
  let w:=fun n=>letter (path n)
  have eq (n : ℕ) : run H w x n=(path n).val:=by
    induction n with
    | zero => rfl
    | succ n ih =>
      have t : path (n+1)=F (path n):=Function.iterate_succ_apply' F n _
      rw [step,ih,t]
  exact ⟨w,fun n=>by rw [eq];exact (path n).property⟩

end
end DvShear

/-- Converse half of the range characterisation: if every point of J is mapped into J, the threshold range is all of J. -/
theorem dv_sp_threshold_invariant_implies_range_subset {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_sp_concurrence_eval (H i) (r i) = r i)
    (R : (ℕ → Fin (m+1)) → ℝ)
    (hR : (∀ w, ∀ n, dv_sp_scheduled_orbit (H ∘ w) (R w) n ∈ Set.Icc (⨅ i, r i) (⨆ i, r i)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (0:ℝ) (R w), Filter.Tendsto (dv_sp_scheduled_orbit (H ∘ w) c) Filter.atTop (nhds 0)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (R w) 1, ∃ n, dv_sp_scheduled_orbit (H ∘ w) c n = 1))
    (hinv : ∀ x ∈ Set.Icc (⨅ i, r i) (⨆ i, r i),
      ∃ i, dv_sp_concurrence_eval (H i) x ∈ Set.Icc (⨅ i, r i) (⨆ i, r i)) :
    Set.Icc (⨅ i, r i) (⨆ i, r i) ⊆ Set.range R := by
  intro x hx
  obtain ⟨C,q,_,hq,s⟩:=DvShear.shrink H hH r hr
  obtain ⟨w,hw⟩:=DvShear.select_path hinv hx
  exact ⟨w,DvShear.unique_stay hq s w (hR.1 w) hw⟩
