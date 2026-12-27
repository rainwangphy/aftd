import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrTwoLevelTripleCore
import AFTD.Kb.GameTheoryEconomics.EjrTwoLevelPairOfMixedCore
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_doubling_pair

Topic: social_choice   Node: eb2362cc32e5

Provenance: original. Related work: OP-22, IN-3040. Compare the open ranking question arXiv:2007.01795 Q2, adjacent-size result arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3. Extends the early level-one guarantee of ejr_two_sizes_crossing_bound at the doubling ratio. See experiments 83740 and 84038 for obstructions to simple greedy choices and 84082 for small-instance tests.

For every approval profile with n positive and every positive integer a such that twice a is at most the number m of candidates, there are committees U of size a and V of size twice a with U contained in V. The committee V satisfies extended justified representation at size twice a. For each level r equal to one or two, every r-cohesive group at size a has some voter approving at least r members of U.
-/

theorem ejr_doubling_pair {n m a : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hb : 2*a ≤ m) :
    ∃ U V : Finset (Fin m), U.card = a ∧ U ⊆ V ∧ is_ejr_committee A (2*a) V ∧
      ∀ r, 1 ≤ r → r ≤ 2 → ∀ G, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ U).card := by
  apply ejr_two_level_pair_of_mixed_core A hn ha (by omega) hb
  intro S low
  apply ejr_two_level_triple_core A hn ha le_rfl (by omega) S
  intro r hr G gs co
  have bound := low r hr G gs co
  by_contra! big
  have prod := Nat.mul_le_mul_right a (show 4 ≤ r by omega)
  omega
