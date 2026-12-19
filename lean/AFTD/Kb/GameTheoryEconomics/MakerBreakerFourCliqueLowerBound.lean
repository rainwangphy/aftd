import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueSafe
import AFTD.Kb.GameTheoryEconomics.MakerBreakerFourCliqueFloor
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# maker_breaker_four_clique_lower_bound

Topic: combinatorial_games   Node: 229fe8957cda

Provenance: formalization of a published result. Source: arXiv:2612.27130, Theorem 4.3 and Claim 4.4. The explicit bound for bias divisible by three in the proof of Theorem 4.3. The accompanying floor lemma covers arbitrary biases. The proof uses a degree-sum invariant in place of the stopping-time argument of Claim 4.4.

For every n, t, q in the natural numbers with 3 dividing t and q ≤ t² / 72 using natural division, maker_breaker_four_clique_safe n t q holds with empty initial Maker set and initial free set the edge finset of the top simple graph on Fin n. Thus in the (1:t) game on the complete graph with Maker first, Breaker has a strategy preventing a Maker four-clique through q Maker moves or until exhaustion of the board.
-/

theorem maker_breaker_four_clique_lower_bound (n t q : ℕ) (ht : 3 ∣ t) (hq : q ≤ t^2 / 72) :
    maker_breaker_four_clique_safe n t q ∅ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  apply maker_breaker_four_clique_floor
  obtain ⟨k,rfl⟩ := ht
  rw [show 3*k/3=k by omega]
  have h : q*72 ≤ (3*k)^2 := (Nat.le_div_iff_mul_le (by decide : 0 < 72)).mp hq
  nlinarith only [h]
