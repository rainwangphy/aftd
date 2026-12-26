import AFTD.Prelude
import AFTD.Kb.Tcs.IsPartitionCollisionMatrix
import AFTD.Kb.Tcs.UlamSim

/-!
# optimal_partition_lsh_distortion

Topic: algorithms   Node: 48f915a9efc2

Provenance: formalization of a published result. Source: arXiv:2612.40672:188

The optimal partition LSH distortion Delta_*(n) for normalized Ulam similarity on Equiv.Perm (Fin n), defined as the infimum over D ≥ 1 such that there exists a partition collision matrix P satisfying Sim(π, σ)/D ≤ P(π, σ) ≤ Sim(π, σ) for all π, σ.
-/

/-- The optimal partition LSH distortion Delta_*(n) for normalized Ulam similarity. -/
noncomputable def optimal_partition_lsh_distortion (n : ℕ) : ℝ := sInf { D : ℝ | 1 ≤ D ∧ ∃ P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ,
    is_partition_collision_matrix n P ∧
    ∀ π σ, ulam_sim n π σ / D ≤ P π σ ∧ P π σ ≤ ulam_sim n π σ }
