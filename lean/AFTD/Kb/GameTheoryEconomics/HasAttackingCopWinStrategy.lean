import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AttackingCopsCanWinFrom

/-!
# HasAttackingCopWinStrategy

Topic: combinatorial_games   Node: 91e06f3c8dd5

Provenance: formalization of a published result. Source: arXiv:2612.35905, Section 1

The cop player has a winning strategy with k cops in the game of Cops and Attacking Robbers on G if there exists an initial placement of k cops from which cops can capture the robber against any initial placement of the robber.
-/

/-- The cop player has a winning strategy with k cops in the game of Cops and Attacking Robbers on G. -/
def HasAttackingCopWinStrategy {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop := ∃ C₀ : List V, C₀.length = k ∧ ∀ R₀ : V, AttackingCopsCanWinFrom G C₀ R₀
