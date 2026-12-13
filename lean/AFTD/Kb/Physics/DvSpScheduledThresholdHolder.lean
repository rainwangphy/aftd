import AFTD.Prelude
import AFTD.Kb.Physics.DvSpUniformInverseContraction
import AFTD.Kb.Physics.DvSpScheduledThresholdExists
import AFTD.Kb.Physics.DvSpScheduledOrbit
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.SpTreeMinPathLen
import AFTD.Kb.Physics.SpTreeTerminalBridgeCount
import AFTD.Kb.Physics.DvSpConcurrenceEval

/-!
# dv_sp_scheduled_threshold_holder

Topic: quantum_mechanics   Node: c8957002902a

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

Given a threshold function R satisfying the three dynamical clauses, there are C>0 and q in (0,1) such that any two schedules agreeing on indices 0..n−1 have thresholds differing by at most C q^n.
-/

/-- Geometric prefix stability: schedules agreeing on their first n letters have thresholds within C q^n. -/
theorem dv_sp_scheduled_threshold_holder {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (hH : ∀ i, sp_tree_terminal_bridge_count (H i) = 0 ∧ 2 ≤ sp_tree_min_path_len (H i))
    (r : Fin (m+1) → ℝ) (hr : ∀ i, r i ∈ Set.Ioo (0 : ℝ) 1 ∧ dv_sp_concurrence_eval (H i) (r i) = r i)
    (R : (ℕ → Fin (m+1)) → ℝ)
    (hR : (∀ w, ∀ n, dv_sp_scheduled_orbit (H ∘ w) (R w) n ∈ Set.Icc (⨅ i, r i) (⨆ i, r i)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (0:ℝ) (R w), Filter.Tendsto (dv_sp_scheduled_orbit (H ∘ w) c) Filter.atTop (nhds 0)) ∧
      (∀ w, ∀ c ∈ Set.Ioo (R w) 1, ∃ n, dv_sp_scheduled_orbit (H ∘ w) c n = 1)) :
    ∃ C q : ℝ, 0 < C ∧ q ∈ Set.Ioo (0:ℝ) 1 ∧
      ∀ (w v : ℕ → Fin (m+1)) (n : ℕ), (∀ j : ℕ, j < n → w j = v j) → |R w - R v| ≤ C * q^n := by
  obtain ⟨C,q,hc,hq,s⟩:=DvShear.shrink H hH r hr
  refine ⟨C,q,hc,hq,?_⟩
  intro w v n p
  exact s n w _ _ (hR.1 w 0) (hR.1 v 0) (hR.1 w n)
    (by rw [DvShear.prefix_run H w v _ n p];exact hR.1 v n)
