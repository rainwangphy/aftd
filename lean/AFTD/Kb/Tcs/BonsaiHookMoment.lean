import AFTD.Prelude

/-!
# bonsai_hook_moment

Topic: combinatorics   Node: 637a3144f0c5

Provenance: formalization of a published result. Source: Adrián Lillo and Mercedes Rosas, Record partitions determine rooted forests: a Hopf-algebraic approach, arXiv:2612.18870, Conjecture 6.9 in the equivalent hook formulation of Corollary 7.7 and Remark 7.8. Trees are represented by their inclusive ancestor orders. https://arxiv.org/pdf/2612.18870

For any natural n, relation A on Fin n and natural k, take the rational sum over all k-element subsets S of Fin n of the number of vertices u satisfying A u v for every v in S divided by the number satisfying A u v for some v in S. Use rational division with zero denominator giving zero. No order assumption is built into this function.
-/

noncomputable def bonsai_hook_moment {n : ℕ}
    (A : Fin n → Fin n → Prop) (k : ℕ) : ℚ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    ({u : Fin n | ∀ v ∈ S, A u v}.ncard : ℚ) /
      ({u : Fin n | ∃ v ∈ S, A u v}.ncard : ℚ)
