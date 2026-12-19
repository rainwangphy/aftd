import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafe

/-!
# maker_breaker_four_clique_safe_succ

Topic: combinatorial_games   Node: 3b6369d1ba86

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Helper for the four-clique lower bound in the biased Maker–Breaker game.

Safety for q+1 turns holds exactly when Maker currently has no four-clique and each possible Maker move has a legal Breaker reply leaving a safe state for q turns. Maker adds the chosen free edge to M and both players’ new claims leave F.
-/

open Finset in
theorem maker_breaker_four_clique_safe_succ (n t q : ℕ) (M F : Finset (Sym2 (Fin n))) :
    maker_breaker_four_clique_safe n t (q+1) M F ↔
      (SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))).CliqueFree 4 ∧
      ∀ u v : Fin n, s(u,v) ∈ F →
        ∃ R : Finset (Sym2 (Fin n)), R ⊆ F.erase s(u,v) ∧
          R.card = min t (F.erase s(u,v)).card ∧
          maker_breaker_four_clique_safe n t q (insert s(u,v) M) (F.erase s(u,v) \ R) := by
  rfl
