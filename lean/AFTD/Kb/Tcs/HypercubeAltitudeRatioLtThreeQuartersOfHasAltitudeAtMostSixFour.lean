import AFTD.Prelude
import AFTD.Kb.Tcs.HypercubeAltitudeRatioLtThreeQuartersOfDimSixLeFour
import AFTD.Kb.Tcs.Altitude
import AFTD.Kb.Tcs.HasAltitudeAtMost
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype

/-!
# hypercube_altitude_ratio_lt_three_quarters_of_hasAltitudeAtMost_six_four

Topic: graphs   Node: 32d26e446ff5

Provenance: helper lemma. arXiv:2612.43876 Sec. 6, question 3

If the 6-dimensional Boolean hypercube graph has altitude at most 4 (hasAltitudeAtMost (boolean_hypercube_graph 6) 4), then there exists an integer m ≥ 1 such that (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4.
-/

/-- Sufficiency of an edge-ordering certificate showing hasAltitudeAtMost (boolean_hypercube_graph 6) 4 to witness OP-4698. -/
theorem hypercube_altitude_ratio_lt_three_quarters_of_hasAltitudeAtMost_six_four
    (h : hasAltitudeAtMost (boolean_hypercube_graph 6) 4) :
    ∃ m : ℕ, 1 ≤ m ∧ (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4 := by
  apply hypercube_altitude_ratio_lt_three_quarters_of_dim_six_le_four
  exact Nat.sInf_le h
