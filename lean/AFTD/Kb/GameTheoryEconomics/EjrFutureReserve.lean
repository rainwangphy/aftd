import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_future_reserve

Topic: social_choice   Node: 4dde11cea763

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

A committee W has a reserve at target t if nonnegative rational credits can be assigned to the voters, with a common positive denominator D and numerators q_i. The budget requires t times their sum plus |W| times n to be at most tn. Whenever an entire t-cohesive group falls short of a positive demand l, each member with u approved winners must have credit at least (l−u)/l.
-/

def ejr_future_reserve {n m : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (t : ℕ) : Prop := ∃ D : ℕ, 0 < D ∧ ∃ q : Fin n → ℕ,
    (∑ i, q i) * t + W.card * n * D ≤ t * n * D ∧
    ∀ l : ℕ, 1 ≤ l → ∀ G : Finset (Fin n), is_ejr_cohesive_group A t l G →
      (∀ i ∈ G, (A i ∩ W).card < l) →
        ∀ i ∈ G, l * D ≤ l * q i + (A i ∩ W).card * D
