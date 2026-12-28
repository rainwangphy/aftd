import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsHavocWinningCommittee

/-!
# satisfies_equal_treatment

Topic: social_choice   Node: b02903d8bd76

Provenance: formalization of a published result. Source: arXiv:2612.37812, Definition 3

For a candidate type C with decidable equality and a linear order, HAVOC satisfies equal treatment of identical candidates if for every approval profile A represented as a multiset of finite subsets of C, every natural number k, and all candidates a and b such that for every ballot B in A, a is in B if and only if b is in B, whenever W is a winning committee of size k containing a and not containing b, the committee obtained by erasing a from W and inserting b is also a winning committee.
-/

/-- HAVOC satisfies equal treatment of identical candidates if swapping identical candidates preserves winning. -/
def satisfies_equal_treatment {C : Type*} [DecidableEq C] [LinearOrder C] : Prop := ∀ (A : Multiset (Finset C)) (k : ℕ) (a b : C),
    (∀ B ∈ A, a ∈ B ↔ b ∈ B) →
    ∀ W : Finset C, is_havoc_winning_committee A k W → a ∈ W → b ∉ W →
      is_havoc_winning_committee A k (W.erase a ∪ {b})
