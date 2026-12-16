import AFTD.Prelude
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound

/-!
# disjoint_block_transversal_property

Topic: combinatorics   Node: 47ba93235b46

Provenance: formalization of a published result. Source: OP-3734

A marking rate p has the disjoint block transversal property at scale s if for every finite nonempty palette V partitioned into blocks B of size s and every family Q of nonempty subsets of V of size at most s, the probability under independent Bernoulli(p) marks that every member of Q contains a marked color is at most the sum of s^(-|T|) over all inclusion-minimal hitting sets T of B ∪ Q.
-/

/-- The property that Bernoulli(p) marking probability of hitting Q is at most the minimal hitting set weight of B ∪ Q. -/
def disjoint_block_transversal_property (s : ℕ) (p : ℝ) : Prop := ∀ {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (B : Finset (Finset V)) (Q : Finset (Finset V)),
    (B : Set (Finset V)).PairwiseDisjoint id →
    B.biUnion id = Finset.univ →
    (∀ b ∈ B, b.card = s) →
    (∀ q ∈ Q, q.Nonempty ∧ q.card ≤ s) →
    TransversalBernoulli.avg p Finset.univ
      (fun M => TransversalBernoulli.flag (TransversalBernoulli.hits Q M)) ≤
      uniform_minimal_transversal_weight s (B ∪ Q)
