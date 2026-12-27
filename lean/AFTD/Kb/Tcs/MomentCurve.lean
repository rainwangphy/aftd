import AFTD.Prelude

/-!
# moment_curve

Topic: combinatorics   Node: b4b0d30380c8

Provenance: helper lemma. step towards alternating_tverberg_tolerance_r_two

The moment curve configuration of n points in ℝ^d: the k-th point is (k, k², …, k^d).
-/

/-- The moment curve configuration k ↦ (k, k², …, k^d) on Fin n, used as the canonical order-type homogeneous configuration in ℝ^d. -/
noncomputable def moment_curve (d n : ℕ) (k : Fin n) : Fin d → ℝ := fun j => ((k : ℕ) : ℝ) ^ (j.val + 1)
