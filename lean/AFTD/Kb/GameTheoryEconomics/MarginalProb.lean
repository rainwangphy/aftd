import AFTD.Prelude

/-!
# marginal_prob

Topic: equilibria   Node: 66f3e36e5657

Provenance: formalization of a published result. Source: arXiv:2612.26748 Section 1, p. 1

For a joint distribution p over action profiles in a finite game, the marginal probability of player i playing action s_i is the sum of p(s_i, s_{-i}) over all action profiles s_{-i} of the remaining players.
-/

open Finset in
/-- Marginal probability of player i playing action s_i under joint distribution p. -/
noncomputable def marginal_prob {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (i : Player) (s_i : S i) : ℝ := ∑ s_neg : (j : {j : Player // j ≠ i}) → S j,
  p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩)
