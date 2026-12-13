import AFTD.Prelude

/-!
# migration_phi

Topic: online_algorithms   Node: d8dfc046658a

Provenance: formalization of a published result. Source: scout/2612-11324-an-exponential-lower-bound-on-the-migration-factor-for-onli.md:330

The offset sequence φ_j = 3 * floor(j/2) + (j mod 2) from arXiv:2612.11324.
-/

/-- The offset sequence phi_j = 3 * (j / 2) + (j % 2) used in the lower bound construction. -/
def migration_phi (j : ℕ) : ℕ := 3 * (j / 2) + (j % 2)
