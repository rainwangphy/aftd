import AFTD.Prelude
import AFTD.Kb.NumberTheory.PartitionCountPartsIn
import AFTD.Kb.NumberTheory.PartitionCountMultsIn

/-!
# is_euler_admissible

Topic: elementary_number_theory   Node: 033b4d48661d

Provenance: formalization of a published result. Source: arXiv:2612.49489, (1.1)

A set of parts S is admissible if there exists a set of multiplicities T containing 0 such that the number of partitions of n with parts in S equals the number of partitions of n with multiplicities in T for all n.
-/

/-- A set S of parts is admissible if there exists a multiplicity set T containing 0 with p(S, n) = p_T(n) for all n. -/
def is_euler_admissible (S : Set ℕ) : Prop :=
  ∃ T : Set ℕ, 0 ∈ T ∧ ∀ n : ℕ, partition_count_parts_in S n = partition_count_mults_in T n
