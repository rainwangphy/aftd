import AFTD.Prelude
import AFTD.Kb.Physics.DvSpScheduledOrbitSucc
import AFTD.Kb.Physics.DvSpScheduledOrbitZero
import AFTD.Kb.Physics.SeriesParallelTree
import AFTD.Kb.Physics.DvSpConcurrenceEval
import AFTD.Kb.Physics.DvSpScheduledOrbit

/-!
# dv_sp_threshold_range_subset_implies_invariant

Topic: quantum_mechanics   Node: 3b1f68b05e37

Provenance: helper lemma. step towards dv_sp_scheduled_phase_coding

Suppose every threshold orbit stays in J and the range of the threshold is all of J. Then every x in J has some motif index i with the concurrence map of H i sending x into J.
-/

/-- If the threshold range fills J, every point of J is mapped back into J by some motif. -/
theorem dv_sp_threshold_range_subset_implies_invariant {m : ℕ} (H : Fin (m+1) → SeriesParallelTree)
    (r : Fin (m+1) → ℝ) (R : (ℕ → Fin (m+1)) → ℝ)
    (hR : ∀ w, ∀ n, dv_sp_scheduled_orbit (H ∘ w) (R w) n ∈ Set.Icc (⨅ i, r i) (⨆ i, r i))
    (hrange : Set.range R = Set.Icc (⨅ i, r i) (⨆ i, r i)) :
    ∀ x ∈ Set.Icc (⨅ i, r i) (⨆ i, r i),
      ∃ i, dv_sp_concurrence_eval (H i) x ∈ Set.Icc (⨅ i, r i) (⨆ i, r i) := by
  intro x hx
  obtain ⟨w,rfl⟩:=(show x∈Set.range R by rw [hrange];exact hx)
  exact ⟨w 0,hR w 1⟩
