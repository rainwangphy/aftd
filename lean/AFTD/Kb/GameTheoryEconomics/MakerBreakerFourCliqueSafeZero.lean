import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafe

/-!
# maker_breaker_four_clique_safe_zero

Topic: combinatorial_games   Node: 30d6f3dd76ff

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Helper for the four-clique lower bound in the biased Maker–Breaker game.

With zero turns left the safety predicate is equivalent to the graph of the current Maker edges being four-clique-free.
-/

theorem maker_breaker_four_clique_safe_zero (n t : ℕ) (M F : Finset (Sym2 (Fin n))) :
    maker_breaker_four_clique_safe n t 0 M F ↔
      (SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))).CliqueFree 4 := by
  rfl
