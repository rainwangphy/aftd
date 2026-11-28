import AFTD.Prelude

/-!
# OfflineTCPJob

Topic: algorithms   Node: 598910601f80

Provenance: formalization of a published result. Source: arXiv:2611.33678, Sec. 2 & 7

In offline TCP acknowledgment with batch processing, a job has a rational release time r_j and processing time p_j.
-/

/-- A job in the offline TCP acknowledgment problem with batch processing, with rational release and processing times. -/
structure OfflineTCPJob where
  release : ℚ
  processing : ℚ
