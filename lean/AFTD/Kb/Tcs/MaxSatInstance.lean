import AFTD.Prelude

/-!
# MaxSatInstance

Topic: approximation   Node: f1e9bfdeab33

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2

A MAX SAT instance consists of a set of clause lengths `clauseLengths : Set ℕ`, a non-negative real integer optimum `opt : ℝ` (`0 ≤ opt`), and a strictly positive real SDP relaxation value `sdp : ℝ` (`0 < sdp`) satisfying `opt ≤ sdp`.
-/

/-- A MAX SAT instance characterized by its clause lengths, integer optimum, and SDP relaxation value. -/
structure MaxSatInstance where
  clauseLengths : Set ℕ
  opt : ℝ
  sdp : ℝ
  opt_nonneg : 0 ≤ opt
  sdp_pos : 0 < sdp
  opt_le_sdp : opt ≤ sdp
