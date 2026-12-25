import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LegalCopMove

/-!
# AttackingCopsCanWinFrom

Topic: combinatorial_games   Node: 59400c809e07

Provenance: formalization of a published result. Source: arXiv:2612.35905, Section 1

In the game of Cops and Attacking Robbers on a graph G, cops can force capture from positions C against a robber at R if the robber is already captured, can be captured on the cops' move, or for some legal cop move to C', the cops can win after every robber move R' (where an attacked cop at R' is removed from C').
-/

/-- Cops can force capture from cop positions C and robber position R in the game of Cops and Attacking Robbers. -/
inductive AttackingCopsCanWinFrom {V : Type*} [DecidableEq V] (G : SimpleGraph V) : List V → V → Prop where
  | capture (C : List V) (R : V) (h : R ∈ C) : AttackingCopsCanWinFrom G C R
  | step_capture (C : List V) (R : V) (C' : List V)
      (hC : LegalCopMove G C C') (hcap : R ∈ C') :
      AttackingCopsCanWinFrom G C R
  | step (C : List V) (R : V) (C' : List V)
      (hC : LegalCopMove G C C')
      (hR : ∀ R', (R' = R ∨ G.Adj R R') → AttackingCopsCanWinFrom G (C'.erase R') R') :
      AttackingCopsCanWinFrom G C R
