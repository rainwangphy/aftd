import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MarginalProb
import AFTD.Kb.GameTheoryEconomics.ConditionalProb
import AFTD.Kb.GameTheoryEconomics.BeliefWeightVector

/-!
# belief_weight_vector_ne_of_conditional_prob_ne

Topic: equilibria   Node: 85bb26b8da2b

Provenance: helper lemma. arXiv:2612.26748, proof of Theorem 1

For a player i and actions s_i, t_i in a finite game with strictly positive marginal probabilities, if the conditional probability distributions conditional_prob p i s_i and conditional_prob p i t_i are distinct, then the belief weight vectors belief_weight_vector p i s_i and belief_weight_vector p i t_i are distinct.
-/

open Finset in
/-- Distinct conditional distributions imply distinct belief weight vectors when marginals are positive. -/
lemma belief_weight_vector_ne_of_conditional_prob_ne
    {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (i : Player) (s_i t_i : S i)
    (h_pos : ∀ (j : Player) (s_j : S j), 0 < marginal_prob p j s_j)
    (h_diff : conditional_prob p i s_i ≠ conditional_prob p i t_i) :
    belief_weight_vector p i s_i ≠ belief_weight_vector p i t_i := by
  intro h_eq
  apply h_diff
  ext s_neg
  have h_w := congr_fun h_eq s_neg
  have h_prod_pos : 0 < ∏ j : {j : Player // j ≠ i}, marginal_prob p j.val (s_neg j) := by
    apply Finset.prod_pos
    intro j _
    exact h_pos j.val (s_neg j)
  have h_denom_pos : 0 < Real.sqrt (∏ j : {j : Player // j ≠ i}, marginal_prob p j.val (s_neg j)) :=
    Real.sqrt_pos.mpr h_prod_pos
  have h_denom_ne : Real.sqrt (∏ j : {j : Player // j ≠ i}, marginal_prob p j.val (s_neg j)) ≠ 0 :=
    ne_of_gt h_denom_pos
  change (conditional_prob p i s_i s_neg) / Real.sqrt (∏ j : {j : Player // j ≠ i}, marginal_prob p j.val (s_neg j)) =
         (conditional_prob p i t_i s_neg) / Real.sqrt (∏ j : {j : Player // j ≠ i}, marginal_prob p j.val (s_neg j)) at h_w
  exact (div_left_inj' h_denom_ne).mp h_w
