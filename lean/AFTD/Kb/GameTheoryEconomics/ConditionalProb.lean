import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MarginalProb

/-!
# conditional_prob

Topic: equilibria   Node: 5b77a337e79f

Provenance: formalization of a published result. Source: arXiv:2612.26748 Section 1, Eq. (2)

Given a player i and action s_i, conditional_prob returns the conditional probability distribution over the opponent profile type (j : {j // j ≠ i}) → S j, assigning to each opponent profile s_neg the value p(s_i, s_neg) divided by the marginal probability marginal_prob p i s_i.
-/

open Finset in
/-- Conditional probability distribution over other players' actions given player i plays s_i. -/
noncomputable def conditional_prob {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (i : Player) (s_i : S i) :
    ((j : {j : Player // j ≠ i}) → S j) → ℝ := fun s_neg => p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) / marginal_prob p i s_i
