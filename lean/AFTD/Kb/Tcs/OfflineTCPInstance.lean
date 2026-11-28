import AFTD.Prelude
import AFTD.Kb.Tcs.OfflineTCPJob

/-!
# OfflineTCPInstance

Topic: algorithms   Node: 4642e02c63e4

Provenance: formalization of a published result. Source: arXiv:2611.33678, Sec. 2 & 7

An offline TCP instance consists of a launch fee K > 0 and a list of jobs, each with positive processing time and nonnegative release time.
-/

/-- An instance of the offline TCP acknowledgment problem with batch processing. -/
structure OfflineTCPInstance where
  launchFee : ℚ
  jobs : List OfflineTCPJob
  fee_pos : 0 < launchFee
  proc_pos : ∀ j ∈ jobs, 0 < j.processing
  rel_nonneg : ∀ j ∈ jobs, 0 ≤ j.release
