import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelNoDoubleCycleSegments
import AFTD.Kb.Tcs.PrioritizedBorelEventuallyReturnableStateEdges
import AFTD.Kb.Tcs.PrioritizedBorelEventuallyUnambiguousSegmentsReduction
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.HasWinningStrategyInMem
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Op1385StateWalk

/-!
# prioritized_borel_no_double_cycle_one_state_reduction

Topic: automata   Node: 5be81b66cf0e

Provenance: helper lemma. State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

A universal one-state memory bound b transfers unchanged to a three-priority game whose state transitions fit a fixed graph without two distinct closed state walks on the same public word from the same start.
-/

theorem prioritized_borel_no_double_cycle_one_state_reduction {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (T : Q → Bool → Q → Prop)
    (hT : ∀ e ∈ G.edges, T e.source_state e.dir e.target_state)
    (hcycle : ∀ q xs ys, Op1385StateWalk T q xs q → Op1385StateWalk T q ys q →
      xs.map Prod.fst = ys.map Prod.fst → xs = ys)
    (b : ℕ) (hone : ∀ H : PrioritizedBorelGame Unit 3, HasWinningStrategyInMem H b) :
    HasWinningStrategyInMem G b := by
  let cut (e : TreeGameEdge Q 3) := ¬∃ xs, Op1385StateWalk T e.target_state xs e.source_state
  apply prioritized_borel_eventually_unambiguous_segments_reduction G cut
    (prioritized_borel_no_double_cycle_segments G T hT hcycle) _ b hone
  intro π hl _ hn
  obtain ⟨N,hN⟩ := prioritized_borel_eventually_returnable_state_edges T π (fun n => hT _ (hl n)) (fun n => (hn n).2)
  exact ⟨N,fun n hn hcut => hcut (hN n hn)⟩
