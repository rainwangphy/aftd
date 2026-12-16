import AFTD.Prelude

/-!
# is_k_distance_set

Topic: combinatorics   Node: 74f6c6554f58

Provenance: formalization of a published result. Source: arXiv:2612.20755, Section 1

A subset $S \subseteq \mathbb{R}^d$ is a $K$-distance set for a subfield $K \subseteq \mathbb{R}$ if $|P - P'| \in K$ for all $P, P' \in S$.
-/

/-- A subset S of Euclidean space is a K-distance set for a subfield K of ℝ if all pairwise distances between points in S belong to K. -/
def is_k_distance_set (d : ℕ) (K : Subfield ℝ) (S : Set (EuclideanSpace ℝ (Fin d))) : Prop := ∀ P ∈ S, ∀ P' ∈ S, dist P P' ∈ (K : Set ℝ)
