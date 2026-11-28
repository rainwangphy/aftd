import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.HasWinningStrategyInMem
import AFTD.Kb.Tcs.PrioritizedBorelEncodedArenaWinsFromOneState
import AFTD.Kb.Tcs.PrioritizedBorelBoundedHistoryTraceTracker
import AFTD.Kb.Tcs.PrioritizedBorelPhaseStrategyTransfer
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.BorelGamePlayer

/-!
# prioritized_borel_bounded_state_history_one_state_reduction

Topic: automata   Node: 22a91503548d

Provenance: helper lemma. arXiv:2611.10136, Section 5.2.4, Proposition 27; bounded state-history ambiguity reduction

Consider a finite-state three-priority tree game. Suppose that for every tree node and current state, at most d distinct state sequences of legal finite plays reach that node and state; priority histories are not counted. If every one-state three-priority game has a winning strategy using at most b memory states, then the given game has a winning strategy using at most b times d memory states.
-/

theorem prioritized_borel_bounded_state_history_one_state_reduction {Q : Type} [Fintype Q] (G : PrioritizedBorelGame Q 3) (d b : ℕ) (hfinite : ∀ (v : List Bool) (q : Q), Set.ncard {h : Fin (v.length + 1) → Q | h 0 = G.init_state ∧ h (Fin.last v.length) = q ∧ ∀ i : Fin v.length, ∃ e ∈ G.edges, e.source_node = v.take i.val ∧ e.source_state = h i.castSucc ∧ e.dir = v.get i ∧ e.target_state = h i.succ} ≤ d) (hone : ∀ H : PrioritizedBorelGame Unit 3, HasWinningStrategyInMem H b) : HasWinningStrategyInMem G (b * d) := by
  obtain ⟨start,view,advance,hstart,hadv⟩ := prioritized_borel_bounded_history_trace_tracker G d hfinite
  obtain ⟨pl,M,inst,hcard,σ,hwin⟩ := prioritized_borel_encoded_arena_wins_from_one_state G b hone
  let _ := inst
  obtain ⟨τ,_,_,hτ⟩ := prioritized_borel_phase_strategy_transfer G pl σ start view advance hstart hadv hwin
  exact ⟨pl,M × Fin d,inferInstance,by simpa using Nat.mul_le_mul_right d hcard,τ,hτ⟩
