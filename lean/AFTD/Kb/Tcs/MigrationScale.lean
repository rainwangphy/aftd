import AFTD.Prelude

/-!
# migration_scale

Topic: online_algorithms   Node: be0c14516683

Provenance: helper lemma. Helper for PR-2490: arXiv:2612.11324 (An Exponential Lower Bound on the Migration Factor for Online Makespan Minimization), Section 4, A = 55k.

migration_scale k = 55 * k, for k : ℕ: the place value A = 55k of one unit in the instance of Theorem 3.
-/

/-- The unit length A = 55k of the migration lower-bound instance. -/
def migration_scale (k : ℕ) : ℕ := 55 * k
