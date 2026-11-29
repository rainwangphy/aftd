import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockHistoryBound
import AFTD.Kb.Tcs.PrioritizedBorelSparseClockStrategyPullback
import AFTD.Kb.Tcs.HasWinningStrategyInMem
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.PrioritizedBorelReverseStateHistoriesUnique
import AFTD.Kb.Tcs.Op1385SparseClockArena
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins

/-!
# prioritized_borel_linear_depth_history_reduction

Topic: automata   Node: 8ba4e0cefbaf

Provenance: original. Related work: arXiv:2611.10136, Conjecture 19. Exponential public padding of three-priority Borel games in OP-1385, experiment 44462.

For every finite state type Q and every three-priority game G on Q, there exists a three-priority game H on Q with both of the following properties. For every fixed public node v (a finite list of binary directions) and every fixed terminal state q in Q, the number of legal state sequences of H ending at (v,q) is at most length(v)+1. These are the distinct state sequences counted by op1385StateHistories H v q, with priority choices ignored. For every natural b, the proposition HasWinningStrategyInMem H b implies HasWinningStrategyInMem G b. In each of those propositions at least one player has a winning strategy with at most b memory states.
-/

theorem prioritized_borel_linear_depth_history_reduction {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3) :
    ∃ H : PrioritizedBorelGame Q 3,
      (∀ v q, (op1385StateHistories H v q).ncard ≤ v.length + 1) ∧
      ∀ b, HasWinningStrategyInMem H b → HasWinningStrategyInMem G b := by
  let B := Fintype.card Q + 2
  have hB : 1 < B := by dsimp [B]; omega
  refine ⟨op1385SparseClockArena G B,prioritized_borel_sparse_clock_history_bound G hB (by dsimp [B]; omega),?_⟩
  rintro b ⟨pl,M,inst,hcard,σ,hwin⟩
  obtain ⟨τ,hτ⟩ := prioritized_borel_sparse_clock_strategy_pullback G hB pl σ hwin
  exact ⟨pl,M,inst,hcard,τ,hτ⟩
