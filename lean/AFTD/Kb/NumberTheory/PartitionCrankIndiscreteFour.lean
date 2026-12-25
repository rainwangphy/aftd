import AFTD.Prelude
import AFTD.Kb.NumberTheory.PartitionCrank

/-!
# partition_crank_indiscrete_four

Topic: elementary_number_theory   Node: ec53e1a49055

Provenance: helper lemma. arXiv:2612.39290, Section 1, lines 279-281

The partition crank partition_crank of the indiscrete integer partition Nat.Partition.indiscrete 4 of type Nat.Partition 4 is equal to 4.
-/

/-- Sanity check: the crank of the single-part partition (4) is 4. -/
theorem partition_crank_indiscrete_four :
    partition_crank (Nat.Partition.indiscrete 4) = 4 := rfl
