import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafe
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafeZero
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafeSucc
import AFTD.Kb.GameTheoryEconomics.MakerBreakerPriorityProductBound
import AFTD.Kb.GameTheoryEconomics.MakerBreakerGuardPrecludesFourClique
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueReply

/-!
# maker_breaker_four_clique_budget

Topic: combinatorial_games   Node: 3453f1d55f51

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Helper for the four-clique lower bound in the biased Maker–Breaker game.

Given current Maker and free sets with no loops in their union and with the degree-product and four-cycle invariants, Breaker keeps Maker four-clique-free for q further turns provided 3b≤t and four times the current Maker degree sum plus 8q is at most b squared.
-/

open CliqueBreaker Finset in
theorem maker_breaker_four_clique_budget (n t b q : ℕ) (ht : 3*b ≤ t)
    (M F : Finset (Sym2 (Fin n))) (hd : CliqueBreaker.simple (M ∪ F))
    (hc : CliqueBreaker.ctrl b M F) (hg : CliqueBreaker.guardFour M F)
    (hs : 4 * (∑ w, CliqueBreaker.deg M w) + 8*q ≤ b^2) :
    maker_breaker_four_clique_safe n t q M F := by
  induction q generalizing M F with
  | zero => exact (maker_breaker_four_clique_safe_zero ..).mpr (maker_breaker_guard_precludes_four_clique hg)
  | succ q ih =>
    rw [maker_breaker_four_clique_safe_succ]
    refine ⟨maker_breaker_guard_precludes_four_clique hg,?_⟩
    intro u v he
    have hb : 0 < b := by
      by_contra! hh
      rw [show b=0 by omega] at hs
      omega
    obtain ⟨R,hr,heq,hc',hg'⟩ := maker_breaker_four_clique_reply hb ht hg hc (by omega) hd he
    refine ⟨R,hr,heq,ih _ _ ?_ hc' hg' ?_⟩
    · exact fun x y h => hd x y (shrink he sdiff_subset h)
    · have h := growth M u v
      omega
