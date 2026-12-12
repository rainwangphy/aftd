import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedSatClause
import AFTD.Kb.Tcs.MaxSatCliqueSdpSolution

/-!
# max_sat_clique_sdp_objective

Topic: approximation   Node: 023ae11f22f7

Provenance: formalization of a published result. Source: arXiv:2612.14603, A Self-Contained 4/5-Approximation for General Weighted MAX-SAT, Appendix A.1 (sdpObj for MinimalSDP)

With n : ℕ and F : List (WeightedSatClause n) implicit, takes sol : MaxSatCliqueSdpSolution F and returns the real number ∑ over j : Fin F.length of (F.get j).weight * sol.z j.
-/

noncomputable def max_sat_clique_sdp_objective {n : ℕ} {F : List (WeightedSatClause n)} (sol : MaxSatCliqueSdpSolution F) : ℝ :=
  ∑ j : Fin F.length, (F.get j).weight * sol.z j
