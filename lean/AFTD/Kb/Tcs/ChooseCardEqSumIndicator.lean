import AFTD.Prelude

/-!
# choose_card_eq_sum_indicator

Topic: quantum   Node: 1bf5ed47dbb0

Provenance: helper lemma. folklore

For any finite set U of natural numbers, any subset A ⊆ U, and any natural number k, the binomial coefficient (Nat.choose A.card k : ℝ) equals the sum over all size-k subsets S of U of the indicator that S is a subset of A (1 if S ⊆ A else 0).
-/

open scoped BigOperators in
/-- Expression of the binomial coefficient Nat.choose (|A|, k) as the sum of indicator variables over size-k subsets of the ambient set. -/
lemma choose_card_eq_sum_indicator (U : Finset ℕ) (A : Finset ℕ) (hA : A ⊆ U) (k : ℕ) :
    (A.card.choose k : ℝ) = ∑ S ∈ U.powersetCard k, if S ⊆ A then (1 : ℝ) else 0 := by
  have h_filter : {S ∈ U.powersetCard k | S ⊆ A} = A.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hScard⟩, hSA⟩
      exact ⟨hSA, hScard⟩
    · rintro ⟨hSA, hScard⟩
      exact ⟨⟨hSA.trans hA, hScard⟩, hSA⟩
  rw [Finset.sum_boole, h_filter, Finset.card_powersetCard]
