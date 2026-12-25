import AFTD.Prelude

/-!
# partition_rank

Topic: elementary_number_theory   Node: bfc7cc0ed742

Provenance: formalization of a published result. Source: arXiv:2612.39290, Section 1, line 195

For an integer partition p of n of type Nat.Partition n, its rank partition_rank is the integer defined as (p.parts.fold max 0 : ℤ) - (Multiset.card p.parts : ℤ), representing the largest part minus the number of parts.
-/

/-- The rank of an integer partition: largest part minus the number of parts. -/
def partition_rank {n : ℕ} (p : Nat.Partition n) : ℤ := (p.parts.fold max 0 : ℤ) - (Multiset.card p.parts : ℤ)
