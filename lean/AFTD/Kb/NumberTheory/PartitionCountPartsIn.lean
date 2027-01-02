import AFTD.Prelude

/-!
# partition_count_parts_in

Topic: elementary_number_theory   Node: 32b0ec236a75

Provenance: formalization of a published result. Source: arXiv:2612.49489, Section 1

The number p(S, n) of partitions of n whose parts all belong to S.
-/

/-- Number of partitions of n with all parts in S. -/
noncomputable def partition_count_parts_in (S : Set ℕ) (n : ℕ) : ℕ :=
  (@Finset.filter (Nat.Partition n) (fun π => ∀ m ∈ π.parts, m ∈ S) (Classical.decPred _) Finset.univ).card
