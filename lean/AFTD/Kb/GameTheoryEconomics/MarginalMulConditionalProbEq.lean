import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ConditionalProb
import AFTD.Kb.GameTheoryEconomics.MarginalProb

/-!
# marginal_mul_conditional_prob_eq

Topic: equilibria   Node: bd0ba55ccf86

Provenance: helper lemma. arXiv:2612.26748, Section 1

For any player i, action s_i with positive marginal probability (0 < marginal_prob p i s_i), and opponent profile s_neg, the marginal probability of s_i times the conditional probability conditional_prob p i s_i s_neg equals the joint probability p(s_i, s_neg).
-/

open Finset in
/-- The marginal probability times the conditional probability equals the joint probability. -/
lemma marginal_mul_conditional_prob_eq
    {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (i : Player) (s_i : S i)
    (s_neg : (j : {j : Player // j ≠ i}) → S j)
    (h_pos : 0 < marginal_prob p i s_i) :
    marginal_prob p i s_i * conditional_prob p i s_i s_neg =
    p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) := by
  unfold conditional_prob
  exact mul_div_cancel₀ _ (ne_of_gt h_pos)
