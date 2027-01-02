import AFTD.Prelude

/-!
# partition_count_mults_in

Topic: elementary_number_theory   Node: 39d7563b5235

Provenance: formalization of a published result. Source: arXiv:2612.49489, Section 1

The number p_T(n) of partitions of n in which the multiplicity of every part belongs to T.
-/

/-- Number of partitions of n with all part multiplicities in T. -/
noncomputable def partition_count_mults_in (T : Set ℕ) (n : ℕ) : ℕ :=
  (@Finset.filter (Nat.Partition n) (fun π => ∀ m ∈ π.parts, π.parts.count m ∈ T) (Classical.decPred _) Finset.univ).card
