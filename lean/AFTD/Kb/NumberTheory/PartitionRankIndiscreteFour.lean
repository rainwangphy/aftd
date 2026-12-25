import AFTD.Prelude
import AFTD.Kb.NumberTheory.PartitionRank

/-!
# partition_rank_indiscrete_four

Topic: elementary_number_theory   Node: 7636a84eab49

Provenance: helper lemma. arXiv:2612.39290, Section 1, Figure 1.1

The partition rank partition_rank of the indiscrete integer partition Nat.Partition.indiscrete 4 of type Nat.Partition 4 is equal to 3.
-/

/-- Sanity check: the rank of the single-part partition (4) is 3. -/
theorem partition_rank_indiscrete_four :
    partition_rank (Nat.Partition.indiscrete 4) = 3 := rfl
