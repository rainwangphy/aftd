import AFTD.Prelude
import AFTD.Kb.Tcs.DecreasingAdWordsInstance
import AFTD.Kb.Tcs.AdWordsAllocation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# is_priority_allocation

Topic: online_algorithms   Node: f8b291cf4e05

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given a decreasing AdWords instance I and a labeling c : Fin n -> Fin L, an allocation y satisfies priority routing if for every round t : Fin T and every advertiser k : Fin n eligible in round t (k ∈ I.E t), if the accumulated load on k up to round t is strictly less than I.B k, then the entire round demand is served (∑ i, y.x t i = I.d t) and any advertiser i receiving demand (0 < y.x t i) has class at most c k (c i <= c k).
-/

/-- Priority allocation property: routes demand to the lowest non-full class and rejects only when full. -/
def is_priority_allocation {n T L : ℕ} (I : DecreasingAdWordsInstance n T) (c : Fin n → Fin L) (y : AdWordsAllocation I) : Prop :=
  ∀ (t : Fin T) (k : Fin n), k ∈ I.E t → (∑ s ∈ Finset.Iic t, y.x s k < I.B k) →
    (∑ i, y.x t i = I.d t) ∧ (∀ i, 0 < y.x t i → c i ≤ c k)
