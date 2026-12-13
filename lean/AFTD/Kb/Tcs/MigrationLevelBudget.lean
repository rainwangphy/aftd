import AFTD.Prelude

/-!
# migration_level_budget

Topic: online_algorithms   Node: 91aaea6c1ddb

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 1.

migration_level_budget k i, for k i : ℕ, is 0 if i = k, otherwise 3 if i = 1, otherwise 2: the budget e_i for extras of level i (Table 1; for k ≥ 2 the root level 1 is not the leaf level).
-/

/-- Extra budget e_i of level i: 0 on leaves, 3 on the root, 2 otherwise. -/
def migration_level_budget (k i : ℕ) : ℕ := if i = k then 0 else if i = 1 then 3 else 2
