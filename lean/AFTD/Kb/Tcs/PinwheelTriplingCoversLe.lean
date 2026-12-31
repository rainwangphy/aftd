import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelTriplingBaseBound
import AFTD.Kb.Tcs.PinwheelTriplingRunBound
import AFTD.Kb.Tcs.PinwheelTriplingPeriods
import AFTD.Kb.Tcs.PinwheelCovers

/-!
# pinwheel_tripling_covers_le

Topic: combinatorics   Node: b4e6aaaf5855

Provenance: helper lemma. OP-4711, IN-3654, arXiv:2612.45509 §8 Problem 2. Tripling family from earlier attempts, including experiments 95312 and 95424. Two forbidden patterns and explicit words from 95622, 95623, 95625 and 95633.

Any finite cover by the tripling team at depth r has length at most 6·3^r.
-/

theorem pinwheel_tripling_covers_le {r n : ℕ} (h : pinwheel_covers (pinwheel_tripling_periods r) n) :
    n ≤ 6 * 3^r := by
  obtain ⟨w,hw⟩ := h
  let f := fun t : ℕ => if ht : t < n then (w ⟨t,ht⟩).val else 4+r
  have ok : WheelCap.Safe (pinwheel_tripling_periods r) f := by
    intro i t u lt et eu
    have un : u < n := by
      by_contra nu
      simp only [f,dif_neg nu] at eu
      omega
    have tn : t < n := lt_trans lt un
    have he : w ⟨t,tn⟩ = i := Fin.ext (by simpa only [f,dif_pos tn] using et)
    have he' : w ⟨u,un⟩ = i := Fin.ext (by simpa only [f,dif_pos un] using eu)
    have bound := hw ⟨t,tn⟩ ⟨u,un⟩ lt (he.trans he'.symm)
    rw [he] at bound
    change pinwheel_tripling_periods r i ≤ u - t at bound
    omega
  apply (pinwheel_tripling_run_bound r f ok).bound 0 n
  intro t _ ht
  have tn : t < n := by omega
  simpa only [f,dif_pos tn] using (w ⟨t,tn⟩).isLt
