import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AttackingCopsCanWinFrom

/-!
# attacking_cops_can_win_from_of_mem

Topic: combinatorial_games   Node: 54ccfaa8508f

Provenance: helper lemma. arXiv:2612.35905, Section 1

In the game of Cops and Attacking Robbers, if any cop occupies the same vertex as the robber, the cops have won.
-/

/-- Cops immediately win if a cop occupies the robber's vertex. -/
theorem attacking_cops_can_win_from_of_mem {V : Type*} [DecidableEq V] (G : SimpleGraph V) (C : List V) (R : V) (h : R ∈ C) : AttackingCopsCanWinFrom G C R := by
  exact AttackingCopsCanWinFrom.capture C R h
