import AFTD.Prelude
import AFTD.Kb.Tcs.MigrationPhi

/-!
# migration_level_offset

Topic: online_algorithms   Node: bc3de964e417

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Table 1.

migration_level_offset k i, for k i : ℕ, is migration_phi (k - 1) + 2 * migration_phi k if i = k, and migration_phi (i - 1) + 2 * migration_phi i + 4 * migration_phi (i + 1) otherwise: the offset target Φ_i of level i (Table 1).
-/

/-- Offset target Φ_i of level i. -/
def migration_level_offset (k i : ℕ) : ℕ := if i = k then migration_phi (k - 1) + 2 * migration_phi k else migration_phi (i - 1) + 2 * migration_phi i + 4 * migration_phi (i + 1)
