import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelSegmentTraceTracker
import AFTD.Kb.Tcs.PrioritizedBorelEventuallyConstantMemoryComponent
import AFTD.Kb.Tcs.PrioritizedBorelEncodedArenaWinsFromOneState
import AFTD.Kb.Tcs.PrioritizedBorelPhaseStrategyTransfer
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.Op1385SegmentTrace
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.Enc1385Game
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.Tcs.HasWinningStrategyInMem

/-!
# prioritized_borel_eventually_unambiguous_segments_reduction

Topic: automata   Node: 3b9954a3a6e1

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

Mark edges so that every legal play uses only finitely many marked edges and any unmarked segment has its encoded trace determined by its starting and ending positions. Then every universal one-state memory bound b for three priorities is also a bound for this game.
-/

theorem prioritized_borel_eventually_unambiguous_segments_reduction {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (cut : TreeGameEdge Q 3 → Prop)
    (huniq : ∀ u p v q a b, Op1385SegmentTrace G cut u p v q a →
      Op1385SegmentTrace G cut u p v q b → a = b)
    (hfin : ∀ π : ℕ → TreeGameEdge Q 3, (∀ n, π n ∈ G.edges) →
      (π 0).source_node = [] ∧ (π 0).source_state = G.init_state →
      (∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
        (π (n+1)).source_state = (π n).target_state) →
      ∃ N, ∀ n ≥ N, ¬cut (π n))
    (b : ℕ) (hone : ∀ H : PrioritizedBorelGame Unit 3, HasWinningStrategyInMem H b) :
    HasWinningStrategyInMem G b := by
  obtain ⟨I,start,view,advance,hroot,hadv,hfixed⟩ := prioritized_borel_segment_trace_tracker G cut huniq
  obtain ⟨pl,M,inst,hcard,σ,hwin⟩ := prioritized_borel_encoded_arena_wins_from_one_state G b hone
  obtain ⟨τ,_,hupdate,hτ⟩ := prioritized_borel_phase_strategy_transfer G pl σ start view advance hroot hadv hwin
  obtain ⟨τ',hw'⟩ := prioritized_borel_eventually_constant_memory_component G pl τ hτ (by
    intro π hl hi hn
    obtain ⟨N,hN⟩ := hfin π hl hi hn
    exact ⟨N,fun n h m i => (hupdate (m,i) (π n)).trans (hfixed i (π n) (hN n h))⟩)
  exact ⟨pl,M,inst,hcard,τ',hw'⟩
