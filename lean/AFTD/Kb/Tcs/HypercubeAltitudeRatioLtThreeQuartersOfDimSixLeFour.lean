import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype
import AFTD.Kb.Tcs.Altitude

/-!
# hypercube_altitude_ratio_lt_three_quarters_of_dim_six_le_four

Topic: graphs   Node: 84507940d29d

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 6, question 3

If the altitude of the 6-dimensional Boolean hypercube graph satisfies altitude (boolean_hypercube_graph 6) ≤ 4, then there exists an integer m ≥ 1 such that (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4.
-/

/-- Sufficiency of altitude(Q_6) ≤ 4 to witness OP-4698 with ratio 4/6 = 2/3 < 3/4. -/
theorem hypercube_altitude_ratio_lt_three_quarters_of_dim_six_le_four
    (h : altitude (boolean_hypercube_graph 6) ≤ 4) :
    ∃ m : ℕ, 1 ≤ m ∧ (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4 := by
  use 6
  refine ⟨by norm_num, ?_⟩
  have h_le : (altitude (boolean_hypercube_graph 6) : ℚ) ≤ 4 := by
    exact_mod_cast h
  linarith
