import AFTD.Prelude

/-!
# pinwheel_tripling_periods

Topic: combinatorics   Node: 6db7d46dad87

Provenance: helper lemma. step towards pinwheel_critical_horizon_bounded

The tripling family of pinwheel instances: a_0 = (3,5,6,6) on 4 agents, and a_{r+1} is a_r with one new agent appended whose period is 6*3^r + 1. So the periods are (3,5,6,6), (3,5,6,6,7), (3,5,6,6,7,19), (3,5,6,6,7,19,55), ... on 4+r agents.
-/

/-- The tripling family a_r of pinwheel instances, with a_0 = (3,5,6,6) and a_{r+1} = a_r appended with 6*3^r + 1. -/
def pinwheel_tripling_periods : (r : ℕ) → Fin (4 + r) → ℕ := fun r => Nat.rec (motive := fun r => Fin (4 + r) → ℕ) ![3, 5, 6, 6] (fun r ih => Fin.snoc ih (6 * 3 ^ r + 1)) r
