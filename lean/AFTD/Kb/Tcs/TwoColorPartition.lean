import AFTD.Prelude

/-!
# TwoColorPartition

Topic: combinatorics   Node: 677d04636757

Provenance: formalization of a published result. Source: arXiv:2612.10649: Combinatorial Properties of Two-Color Partitions Whose Smallest Part Is Odd

A two-color partition of n is an ordered pair of partitions (β, γ) whose sizes sum to n, with parts in β colored blue and parts in γ colored green.
-/

/-- A two-color partition of n represented as a pair of partitions of total size n. -/
structure TwoColorPartition (n : ℕ) where
  n_blue : Fin (n + 1)
  blue : Nat.Partition n_blue.val
  green : Nat.Partition (n - n_blue.val)
deriving DecidableEq, Fintype
