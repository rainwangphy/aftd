import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HavocCommitteeScore

/-!
# is_havoc_winning_committee

Topic: social_choice   Node: ac43ee4abdcd

Provenance: formalization of a published result. Source: arXiv:2612.37812, Algorithm 1 and Proof 4.5

For a candidate type C with decidable equality and a linear order, an approval profile A represented as a multiset of finite subsets of C, a natural number k, and a finite subset W of C, W is a winning committee under HAVOC if the cardinality of W is k and every committee W' of size k has HAVOC committee score at most that of W.
-/

/-- W is a winning committee under HAVOC if it has size k and maximizes total score. -/
def is_havoc_winning_committee {C : Type*} [DecidableEq C] [LinearOrder C]
    (A : Multiset (Finset C)) (k : ℕ) (W : Finset C) : Prop := W.card = k ∧ ∀ W' : Finset C, W'.card = k → havoc_committee_score A W' ≤ havoc_committee_score A W
