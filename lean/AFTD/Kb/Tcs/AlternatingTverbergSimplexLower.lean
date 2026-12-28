import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergTolerantMono
import AFTD.Kb.Tcs.AlternatingTverbergThresholdMem
import AFTD.Kb.Tcs.IsOrderTypeHomogeneousMomentCurve
import AFTD.Kb.Tcs.MomentCurve
import AFTD.Kb.Tcs.AlternatingTverbergNumber
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_simplex_lower

Topic: combinatorics   Node: 0cfda31ab62f

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For m = d+1 ≥ 2, the alternating threshold for m colors at any tolerance exceeds m.
-/

set_option maxHeartbeats 1200000

/-- For m = d+1 ≥ 2, the alternating threshold for m colors at any tolerance exceeds m. -/
theorem alternating_tverberg_simplex_lower {d m t : ℕ} (hd : m = d+1) (hm : 2 ≤ m) :
    m < alternating_tverberg_number d m t := by
  by_contra! h
  have ht := alternating_tverberg_tolerant_mono d m t _ m h
    (alternating_tverberg_threshold_mem hm t)
  let p := moment_curve d m
  have hp := is_order_type_homogeneous_moment_curve d m
  obtain ⟨x,hx⟩ := ht p hp ∅ (by simp)
  have hx' (i : Fin m) : x = p i := by
    have hh : x ∈ convexHull ℝ ({p i} : Set (Fin d → ℝ)) := by
      refine convexHull_mono ?_ (Set.mem_iInter.mp hx i)
      rintro _ ⟨j,⟨hj,_⟩,rfl⟩
      rw [Nat.mod_eq_of_lt j.isLt] at hj
      rw [Fin.ext hj]
      exact Set.mem_singleton _
    simpa using hh
  have hv := congrFun ((hx' ⟨0,by omega⟩).symm.trans (hx' ⟨1,by omega⟩)) (⟨0,by omega⟩ : Fin d)
  norm_num [p,moment_curve] at hv
