import AFTD.Prelude
import AFTD.Kb.Tcs.MaxSatBasicSdpSolution
import AFTD.Kb.Tcs.WeightedSatClause

/-!
# max_sat_basic_sdp_value

Topic: approximation   Node: f87de7a665c5

Provenance: formalization of a published result. Source: arXiv:2611.38240, Section 2, Figure 1, objective.

With n : ℕ and F : List (WeightedSatClause n) implicit, the real objective of D : max_sat_basic_sdp_solution F is the sum over j : Fin F.length of (F.get j).weight times the following probability. Sum D.μ j α over local assignments α : Fin (F.get j).lits.length → Bool that satisfy the clause, meaning that some position r has α r = ((F.get j).lits.get r).2. Unsatisfying assignments contribute zero.
-/

noncomputable def max_sat_basic_sdp_value {n : ℕ} {F : List (WeightedSatClause n)}
    (D : max_sat_basic_sdp_solution F) : ℝ :=
  ∑ j : Fin F.length, (F.get j).weight *
    ∑ α : Fin (F.get j).lits.length → Bool,
      if ∃ r, α r = ((F.get j).lits.get r).2 then D.μ j α else 0
