import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanHypercubeGraph
import AFTD.Kb.Tcs.BooleanHypercubeGraphEdgeSetFintype
import AFTD.Kb.Tcs.Altitude

/-!
# hypercube_altitude_ratio_lt_three_quarters_of_dim_seven_le_five

Topic: graphs   Node: b3c210479b8d

Provenance: formalization of a published result. Source: arXiv:2612.43876 Sec. 6, question 3

If the altitude of the 7-dimensional Boolean hypercube graph satisfies altitude (boolean_hypercube_graph 7) ≤ 5, then there exists an integer m ≥ 1 such that (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4.
-/

/-- Sufficiency of altitude(Q_7) ≤ 5 to witness OP-4698 with ratio 5/7 < 3/4. -/
theorem hypercube_altitude_ratio_lt_three_quarters_of_dim_seven_le_five
    (h : altitude (boolean_hypercube_graph 7) ≤ 5) :
    ∃ m : ℕ, 1 ≤ m ∧ (altitude (boolean_hypercube_graph m) : ℚ) / (m : ℚ) < 3 / 4 := by
  refine ⟨7, by decide, ?_⟩
  have : (altitude (boolean_hypercube_graph 7) : ℚ) ≤ 5 := by exact_mod_cast h
  linarith
