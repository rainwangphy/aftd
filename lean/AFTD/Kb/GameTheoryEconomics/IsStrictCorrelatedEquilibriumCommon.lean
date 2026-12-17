import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MarginalProb

/-!
# is_strict_correlated_equilibrium_common

Topic: equilibria   Node: 41ebea7c5021

Provenance: formalization of a published result. Source: arXiv:2612.26748 Section 1, p. 1; Aumann 1974

A joint distribution p is a strict correlated equilibrium of a game with common payoff function u if for every player i, every recommended action s_i with strictly positive marginal probability under p (0 < marginal_prob p i s_i), and every alternative action t_i ≠ s_i, the unnormalized expected payoff from following recommendation s_i strictly exceeds that from deviating to t_i.
-/

open Finset in
/-- Strict correlated equilibrium of a game with common payoff function u. -/
def is_strict_correlated_equilibrium_common {Player : Type*} [Fintype Player] [DecidableEq Player]
    {S : Player → Type*} [∀ i, Fintype (S i)]
    (p : ((j : Player) → S j) → ℝ) (u : ((j : Player) → S j) → ℝ) : Prop := ∀ (i : Player) (s_i t_i : S i), s_i ≠ t_i → 0 < marginal_prob p i s_i →
  ∑ s_neg : (j : {j : Player // j ≠ i}) → S j,
    p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) *
    u (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) >
  ∑ s_neg : (j : {j : Player // j ≠ i}) → S j,
    p (fun j => if h : j = i then h ▸ s_i else s_neg ⟨j, h⟩) *
    u (fun j => if h : j = i then h ▸ t_i else s_neg ⟨j, h⟩)
