import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelPolynomialAmbiguityExcludesDoubleCycles
import AFTD.Kb.Tcs.PrioritizedBorelNoDoubleCycleOneStateReduction
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.Tcs.HasWinningStrategyInMem
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.Op1385StateWalk

/-!
# prioritized_borel_polynomial_state_ambiguity_one_state_reduction

Topic: automata   Node: 0f56605a46f6

Provenance: original. Related work: State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

For a three-priority Borel tree game, suppose every state transition is allowed by a fixed finite binary-labelled state graph in which the number of state walks between fixed endpoints spelling a word of length n is at most C(n+1)^d. If b is a universal winning memory bound for one-state three-priority games, the given game has a winning strategy using at most b memory states.
-/

theorem prioritized_borel_polynomial_state_ambiguity_one_state_reduction {Q : Type} [Fintype Q]
    (G : PrioritizedBorelGame Q 3) (T : Q → Bool → Q → Prop)
    (hT : ∀ e ∈ G.edges, T e.source_state e.dir e.target_state) (C d : ℕ)
    (hpoly : ∀ p q (w : List Bool), Set.ncard {xs : List (Bool × Q) |
      Op1385StateWalk T p xs q ∧ xs.map Prod.fst = w} ≤ C * (w.length+1)^d)
    (b : ℕ) (hone : ∀ H : PrioritizedBorelGame Unit 3, HasWinningStrategyInMem H b) :
    HasWinningStrategyInMem G b := by
  exact prioritized_borel_no_double_cycle_one_state_reduction G T hT
    (prioritized_borel_polynomial_ambiguity_excludes_double_cycles T C d hpoly) b hone
