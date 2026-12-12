import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AgMinAux

/-!
# planar_necklace_quota_values_three

Topic: fair_division   Node: 6ab6b6d6772e

Provenance: helper lemma. step towards planar_necklace_two_lines_exact_three_agent_quota_region

q(3) = ⌊(9+4)/10⌋ = 1, w(3) = ⌊5/4⌋ = 1, and s(3) = min(⌊3/3⌋, ⌊(9+5)/10⌋) = min(1, 1) = 1.
-/

/-- At n = 3 all three quota formulas q, w, s equal 1. -/
theorem planar_necklace_quota_values_three :
    (3 * 3 + 4) / 10 = 1 ∧ (3 + 2) / 4 = 1 ∧ min (3 / 3) ((3 * 3 + 5) / 10) = 1 := by first | exact ag_min_aux | (apply ag_min_aux <;> assumption) | (apply ag_min_aux <;> simp_all) | simpa using ag_min_aux
