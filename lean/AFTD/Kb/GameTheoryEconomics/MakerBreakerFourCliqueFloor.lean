import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafe
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueBudget
import AFTD.Kb.GameTheoryEconomics.MakerBreakerPriorityProductBound
import AFTD.Kb.GameTheoryEconomics.MakerBreakerGuardPrecludesFourClique

/-!
# maker_breaker_four_clique_floor

Topic: combinatorial_games   Node: 61fa5f95e79d

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Explicit floor version of the all-bias bound in Theorem 4.3, using the degree-sum invariant and both sets of possible diagonals.

On the complete graph on Fin n, in the (1:t) game for any natural bias t, Breaker keeps Maker four-clique-free through any q Maker moves satisfying 8q≤⌊t/3⌋².
-/

open CliqueBreaker Finset in
theorem maker_breaker_four_clique_floor (n t q : ℕ) (hq : 8*q ≤ (t/3)^2) :
    maker_breaker_four_clique_safe n t q ∅ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  apply maker_breaker_four_clique_budget n t (t/3) q (by omega)
  · intro x y h
    simpa only [empty_union,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,
      SimpleGraph.top_adj] using h
  · intro x y _
    simp [deg,near]
  · intro a b c d h
    exact (notMem_empty _ h).elim
  · simpa [deg,near] using hq
