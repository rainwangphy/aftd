import AFTD.Prelude

/-!
# belief_weight_vector

Topic: equilibria   Node: bf14f7f02bb8

Provenance: formalization of a published result. Source: arXiv:2612.26748 Section 2, p. 2

For a player i and action s_i under joint distribution p, the belief weight vector w(s_i) assigns to each profile s_{-i} of the other players the conditional probability p(s_{-i} | s_i) divided by the square root of the product of marginal probabilities of the other players' actions.
-/

open Finset in
/-- Belief weight vector w(s_i) assigning scaled conditional probabilities to other players' actions. -/
noncomputable def belief_weight_vector {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (i : Player) (s_i : S i) :
    ((j : {j : Player // j ≠ i}) → S j) → ℝ :=
  let marg (j : Player) (s_j : S j) : ℝ :=
    ∑ s_neg : (k : {k : Player // k ≠ j}) → S k,
      p (fun k => if h : k = j then h ▸ s_j else s_neg ⟨k, h⟩)
  let cond (s_neg : (j : {j : Player // j ≠ i}) → S j) : ℝ :=
    p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) / marg i s_i
  fun s_neg =>
    cond s_neg / Real.sqrt (∏ j : {j : Player // j ≠ i}, marg j.val (s_neg j))
