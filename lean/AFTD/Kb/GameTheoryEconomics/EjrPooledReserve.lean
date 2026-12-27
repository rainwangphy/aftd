import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_pooled_reserve

Topic: social_choice   Node: 0d9383daf67a

Provenance: helper lemma. OP-22, arXiv:2007.01795 Q2. A fractional variant of the fixed-target reserve criterion, motivated by the pricing argument in arXiv:2302.01989 and experiments 81910, 81918. The profile compresses the initial representation of the voters into one candidate, since only the two targets 13 and 16 are needed.

A candidate set W has pooled reserves for target size t if voters have nonnegative rational credits q with total at most t minus the size of W, and in every entirely unsatisfied t-cohesive group of positive demand l, the sum over its members of q divided by the remaining approvals each needs to reach l is at least one.
-/

def ejr_pooled_reserve {n m : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (t : ℕ) : Prop := ∃ q : Fin n → ℚ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) + (W.card : ℚ) ≤ (t : ℚ) ∧
    ∀ l : ℕ, 1 ≤ l → ∀ G : Finset (Fin n), is_ejr_cohesive_group A t l G →
    (∀ i ∈ G, (A i ∩ W).card < l) →
      1 ≤ ∑ i ∈ G, q i / ((l - (A i ∩ W).card : ℕ) : ℚ)
