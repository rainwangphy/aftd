import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelStatePredictorTraceTracker
import AFTD.Kb.Tcs.PrioritizedBorelEventuallyConstantMemoryComponent
import AFTD.Kb.Tcs.PrioritizedBorelEncodedArenaWinsFromOneState
import AFTD.Kb.Tcs.PrioritizedBorelPhaseStrategyTransfer
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.HasWinningStrategyInMem

/-!
# prioritized_borel_eventually_predicted_state_reduction

Topic: automata   Node: 7beca46236b6

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

If a fixed predictor of the next state from the public node, current state and chosen direction makes only finitely many errors on every legal play, then every universal one-state bound b transfers to the given three-priority game without an increase.
-/

theorem prioritized_borel_eventually_predicted_state_reduction {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (P : List Bool → Q → Bool → Q)
    (hp : ∀ π : ℕ → TreeGameEdge Q 3, (∀ n, π n ∈ G.edges) →
      (π 0).source_node = [] ∧ (π 0).source_state = G.init_state →
      (∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
        (π (n+1)).source_state = (π n).target_state) →
      ∃ N, ∀ n ≥ N, (π n).target_state = P (π n).source_node (π n).source_state (π n).dir)
    (b : ℕ) (hone : ∀ H : PrioritizedBorelGame Unit 3, HasWinningStrategyInMem H b) :
    HasWinningStrategyInMem G b := by
  obtain ⟨I,start,view,advance,hroot,hadv,hfixed⟩ := prioritized_borel_state_predictor_trace_tracker G P
  obtain ⟨pl,M,inst,hcard,σ,hwin⟩ := prioritized_borel_encoded_arena_wins_from_one_state G b hone
  obtain ⟨τ,_,hupdate,hτ⟩ := prioritized_borel_phase_strategy_transfer G pl σ start view advance hroot hadv hwin
  obtain ⟨τ',hw'⟩ := prioritized_borel_eventually_constant_memory_component G pl τ hτ (by
    intro π hl hi hn
    obtain ⟨N,hN⟩ := hp π hl hi hn
    exact ⟨N,fun n h m i => (hupdate (m,i) (π n)).trans (hfixed i (π n) (hN n h))⟩)
  exact ⟨pl,M,inst,hcard,τ',hw'⟩
