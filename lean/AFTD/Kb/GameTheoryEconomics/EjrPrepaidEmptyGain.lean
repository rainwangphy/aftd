import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrBoostAfford
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_prepaid_empty_gain

Topic: social_choice   Node: 1e9e08b8f728

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Constructing a zero-price solution to the prepaid high-demand test using seed surplus.

For an empty family the seed count can be carried as surplus without any purchases.
-/

open Finset EJRPrepaid EJRBoost EJRThree

theorem ejr_prepaid_empty_gain {n a t z : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (ht : 4 ≤ t) (ds : D ⊆ S)
    (empty : F = ∅) (need : z ≤ D.card) : surplus S D F a t z := by
  subst F
  refine ⟨∅,[],Subset.rfl,by simp [afford,rest],by simp [inside],by simp,by simp,?_⟩
  rw [List.length_nil,mul_zero,zero_add]
  apply Nat.mul_le_mul_left
  refine le_trans need ?_
  rw [← sumJ ds]
  apply sum_le_sum
  intro i _
  by_cases d : i ∈ D
  · simp [net,initial,bonus,deg,jr,rest,d]
    omega
  · simp [jr,d]
