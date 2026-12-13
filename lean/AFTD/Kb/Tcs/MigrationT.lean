import AFTD.Prelude

/-!
# migration_T

Topic: online_algorithms   Node: f8c0f9d4fa9c

Provenance: formalization of a published result. Source: scout/2612-11324-an-exponential-lower-bound-on-the-migration-factor-for-onli.md:330

The target makespan T = 880k = 16A from arXiv:2612.11324.
-/

/-- The optimal makespan target T = 880k = 16A for the lower bound instance. -/
def migration_T (k : ℕ) : ℕ := 880 * k
