import AFTD.Prelude

/-!
# IsUniformPartition

Topic: combinatorics   Node: 02ca02814f88

Provenance: formalization of a published result. Source: arXiv:2612.33827 Lemma 2.1

A family $\pi$ of subsets of a finite type $Z$ is a uniform partition of $Z$ into $m$ parts of size $q$ if $\pi$ consists of $m$ pairwise disjoint subsets each of cardinality $q$ whose union is $Z$.
-/

/-- A collection of subsets of a finite type Z is a uniform partition into m parts of size q if it has cardinality m, each part has cardinality q, the parts are pairwise disjoint, and their union is the entire type. -/
def IsUniformPartition {Z : Type*} [Fintype Z] [DecidableEq Z] (m q : ℕ) (π : Finset (Finset Z)) : Prop :=
  π.card = m ∧ (∀ A ∈ π, A.card = q) ∧ (↑π : Set (Finset Z)).PairwiseDisjoint id ∧ π.biUnion id = Finset.univ
