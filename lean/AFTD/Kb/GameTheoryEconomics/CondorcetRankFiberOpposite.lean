import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_rank_fiber_opposite

Topic: social_choice   Node: 4699c2ca12e1

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For two initial segments A and E of N marks, the fraction in A and outside E is at most the product of the two marginal fractions.
-/

open Finset
set_option maxHeartbeats 2000000

theorem condorcet_rank_fiber_opposite
    {N : ℕ} (A E : Finset (Fin N))
    (ha : ∀ x ∈ A, ∀ y, y ≤ x → y ∈ A)
    (he : ∀ x ∈ E, ∀ y, y ≤ x → y ∈ E) :
    N * (A \ E).card ≤ A.card * (N - E.card) := by
  classical
  rcases (A \ E).eq_empty_or_nonempty with h|h
  · simp [h]
  obtain ⟨i,hi⟩ := h
  obtain ⟨hai,hei⟩ := mem_sdiff.mp hi
  have s : E ⊆ A := by
    intro j hj
    exact ha i hai j (le_of_not_gt (fun h => hei (he j hj i h.le)))
  rw [card_sdiff_of_subset s,Nat.mul_sub,Nat.mul_sub,mul_comm N A.card]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_right E.card (show A.card ≤ N by simpa using card_le_univ A)) _
