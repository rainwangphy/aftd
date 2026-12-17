import AFTD.Prelude

/-!
# common_payoff

Topic: equilibria   Node: f3473caf3c76

Provenance: formalization of a published result. Source: arXiv:2612.26748 Section 2, Eq. (5)

The common payoff function constructed from joint distribution p by subtracting from the likelihood ratio L(s) = p(s) / ∏_j p_j(s_j) half of the sum over all players j of the conditional expectations of L given action s_j.
-/

open Finset in
/-- The common payoff function constructed from likelihood ratios and conditional expectations. -/
noncomputable def common_payoff {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (s : (j : Player) → S j) : ℝ :=
  let marg (i : Player) (s_i : S i) : ℝ :=
    ∑ s_neg : (j : {j : Player // j ≠ i}) → S j,
      p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩)
  let cond (i : Player) (s_i : S i) (s_neg : (j : {j : Player // j ≠ i}) → S j) : ℝ :=
    p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) / marg i s_i
  let L (s' : (j : Player) → S j) : ℝ :=
    p s' / ∏ j : Player, marg j (s' j)
  let h (j : Player) (s_j : S j) : ℝ :=
    ∑ s_neg : (k : {k : Player // k ≠ j}) → S k,
      cond j s_j s_neg * L (fun k => if h_eq : k = j then h_eq ▸ s_j else s_neg ⟨k, h_eq⟩)
  L s - (1 / 2) * ∑ j : Player, h j (s j)
