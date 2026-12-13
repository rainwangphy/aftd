import AFTD.Prelude

/-!
# migration_level_units

Topic: online_algorithms   Node: 9a618ebbe963

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 1.

migration_level_units k i, for k i : ℕ, is 3 if i = k and 7 otherwise: the number of units u_i of a level-i machine (Table 1: 7 on inner levels, 3 on the leaf level k).
-/

/-- Units u_i of level i: 3 on the leaf level, 7 otherwise. -/
def migration_level_units (k i : ℕ) : ℕ := if i = k then 3 else 7
