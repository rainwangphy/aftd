import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AdmitsDecisiveCoalitionLe
import AFTD.Kb.GameTheoryEconomics.MinDecisiveCoalitionBound

/-!
# op_4800_min_bound_eq_five_iff

Topic: social_choice   Node: 7594b22d13d6

Provenance: helper lemma. arXiv:2612.47219, Remark 5

Given that the minimum bound k is at least 5 and that 6 is an upper bound on decisive coalition sizes, k is equal to 5 if and only if every responsively efficient and Kelly-strategyproof social choice function on at least 5 alternatives admits a decisive coalition of at most 5 voters.
-/

/-- Given that the minimum bound k is at least 5 and at most 6, k = 5 iff every efficient and strategyproof SCF admits a decisive coalition of size at most 5. -/
theorem op_4800_min_bound_eq_five_iff (hge : 5 ≤ min_decisive_coalition_bound) (h6 : admits_decisive_coalition_le 6) : min_decisive_coalition_bound = 5 ↔ admits_decisive_coalition_le 5 := by
  constructor
  · intro h
    have hmem := Nat.sInf_mem (s := {k | admits_decisive_coalition_le k}) ⟨6, h6⟩
    change admits_decisive_coalition_le min_decisive_coalition_bound at hmem
    rwa [h] at hmem
  · intro h5
    have hle : min_decisive_coalition_bound ≤ 5 := Nat.sInf_le h5
    exact le_antisymm hle hge
