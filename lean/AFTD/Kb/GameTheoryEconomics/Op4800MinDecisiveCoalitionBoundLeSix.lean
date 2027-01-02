import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdmitsDecisiveCoalitionLe
import AFTD.Kb.GameTheoryEconomics.MinDecisiveCoalitionBound

/-!
# op_4800_min_decisive_coalition_bound_le_six

Topic: social_choice   Node: bf9f70b48819

Provenance: formalization of a published result. Source: arXiv:2612.47219, Remark 5

Remark 5 of arXiv:2612.47219: If every responsively efficient and Kelly-strategyproof social choice function on at least 5 alternatives admits a decisive coalition of at most 6 voters, then the minimum such bound k is at most 6.
-/

/-- Remark 5 of arXiv:2612.47219: If 6 is an upper bound on decisive coalition size, then the minimum bound k is at most 6. -/
theorem op_4800_min_decisive_coalition_bound_le_six (h6 : admits_decisive_coalition_le 6) : min_decisive_coalition_bound ≤ 6 := Nat.sInf_le h6
