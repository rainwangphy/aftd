import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelEventuallyNonincreasingMemoryComponent
import AFTD.Kb.Tcs.FiniteMemoryStrategy
import AFTD.Kb.Tcs.TreeGameEdge
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.PrioritizedBorelStrategyWins
import AFTD.Kb.Tcs.PrioritizedBorelGame
import AFTD.Kb.Tcs.BorelGamePlayer
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prioritized_borel_eventually_constant_memory_component

Topic: automata   Node: 2282fde251e0

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19 and Proposition 27. Strategy compression for OP-1385.

A winning strategy on product memory can discard its second component when along every legal play all sufficiently late edges fix that component for all memory values.
-/

theorem prioritized_borel_eventually_constant_memory_component {Q M I : Type} {k : ℕ}
    (G : PrioritizedBorelGame Q k) (pl : BorelGamePlayer) (σ : FiniteMemoryStrategy G pl (M × I))
    (hw : PrioritizedBorelStrategyWins G pl σ)
    (hevent : ∀ π : ℕ → TreeGameEdge Q k, (∀ n, π n ∈ G.edges) →
      (π 0).source_node = [] ∧ (π 0).source_state = G.init_state →
      (∀ n, (π (n+1)).source_node = (π n).source_node ++ [(π n).dir] ∧
        (π (n+1)).source_state = (π n).target_state) →
      ∃ N, ∀ n ≥ N, ∀ m i, (σ.update (m,i) (π n)).2 = i) :
    ∃ τ : FiniteMemoryStrategy G pl M, PrioritizedBorelStrategyWins G pl τ := by
  obtain ⟨ord,wf⟩ := exists_wellFoundedLT I
  letI : LinearOrder I := ord
  letI : WellFoundedLT I := wf
  apply prioritized_borel_eventually_nonincreasing_memory_component G pl σ hw
  intro π hl hi hn
  obtain ⟨N,hN⟩ := hevent π hl hi hn
  exact ⟨N,fun n hn m i => (hN n hn m i).le⟩
