import AFTD.Prelude
import AFTD.Kb.Tcs.RandomHashCollisionMatrixIffPartition
import AFTD.Kb.Tcs.OptimalPartitionLshDistortionAttained
import AFTD.Kb.Tcs.IsPartitionCollisionMatrix
import AFTD.Kb.Tcs.UlamSim
import AFTD.Kb.Tcs.OptimalPartitionLshDistortion

/-!
# partition_representation_and_optimal_distortion_attained

Topic: algorithms   Node: 7e6394b20aa7

Provenance: formalization of a published result. Source: arXiv:2612.40672 Proposition 4

Proposition 4 (arXiv:2612.40672): For every natural number n ≥ 1, both of the following hold: (1) For every real matrix P on Equiv.Perm (Fin n), there exist a finite type Y with DecidableEq Y and a probability distribution w on functions f : Equiv.Perm (Fin n) → Y (satisfying w(f) ≥ 0 for all f and ∑ f, w(f) = 1) such that P(π, σ) = ∑ f, w(f) * (if f π = f σ then 1 else 0) for all π, σ if and only if is_partition_collision_matrix n P; (2) 1 ≤ optimal_partition_lsh_distortion n and there exists a partition collision matrix P (is_partition_collision_matrix n P) such that ulam_sim n π σ / optimal_partition_lsh_distortion n ≤ P π σ ≤ ulam_sim n π σ for all permutations π, σ.
-/

open scoped BigOperators in
/-- Proposition 4: the set of collision matrices on Equiv.Perm (Fin n) equals the convex hull of partition matrices, and the optimal LSH distortion is attained. -/
theorem partition_representation_and_optimal_distortion_attained (n : ℕ) (hn : 1 ≤ n) :
    (∀ P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ,
      (∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y)
        (w : (Equiv.Perm (Fin n) → Y) → ℝ),
        (∀ f, 0 ≤ w f) ∧ (∑ f, w f = 1) ∧
        ∀ π σ, P π σ = ∑ f, w f * (if f π = f σ then (1 : ℝ) else 0)) ↔
      is_partition_collision_matrix n P) ∧
    (1 ≤ optimal_partition_lsh_distortion n ∧
      ∃ P : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → ℝ,
        is_partition_collision_matrix n P ∧
        ∀ π σ, ulam_sim n π σ / optimal_partition_lsh_distortion n ≤ P π σ ∧
               P π σ ≤ ulam_sim n π σ) := ⟨random_hash_collision_matrix_iff_partition n, optimal_partition_lsh_distortion_attained n hn⟩
