import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGapRigidity
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_criterion

Topic: combinatorics   Node: 2e07d7a58a1c

Provenance: helper lemma. OP-4544, IN-4040. arXiv:2403.02276 Conjecture 1 at common length three, arXiv:2612.40620 Section 6. Mean rank test in the campaign for ulam_three_anticode.

For a triple-sharing family of at least n!/6 permutations on n≥3 labels, if the difference of the rank sums of some two distinct labels is at least (n+1)(3|F|/2−n!/6), the family consists exactly of all permutations with one prescribed order on three fixed labels.
-/

open UBound Finset

theorem ulam_rank_criterion {n : ℕ} (hn : 3 ≤ n) (F : Fam n) (ha : Anti F (n-3))
    (big : n.descFactorial (n-3) ≤ F.card)
    (spread : ∃ x y : Fin n, x ≠ y ∧
        3 * (n+1) * F.card + 2 * (∑ w ∈ F, pos w x) ≤
        2 * (n+1) * n.descFactorial (n-3) + 2 * (∑ w ∈ F, pos w y)) :
    ∃ (Q : Pool n) (z : Word n), Q.card=n-3 ∧ F=cylinder z Q := by
  obtain ⟨x,y,ne,h⟩ := spread
  refine (ulam_gap_rigidity hn ne F ha ?_).2.2 big
  have cost : (∑ w ∈ F, pos w y) ≤ (∑ w ∈ F, pos w x) + ∑ w ∈ F, (pos w y - pos w x) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun w _ => by omega
  nlinarith only [h,cost,Nat.mul_le_mul_left (n+1) big]
