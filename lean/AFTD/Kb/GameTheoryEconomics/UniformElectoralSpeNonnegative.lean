import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsUniformElectoralSpe
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff

/-!
# uniform_electoral_spe_nonnegative

Topic: equilibria   Node: 00c55fb6b467

Provenance: helper lemma. Helper for OP-3782, arXiv:2612.23214, Section 2 and Remark 3. The uniform game uses the exact midpoint formula and observes every earlier action.

In any n-player uniform electoral subgame perfect equilibrium σ, after any valid history h shorter than n, the payoff of the next prescribed action in play to completion is nonnegative.
-/

theorem uniform_electoral_spe_nonnegative {n : ℕ} {σ : List (Option ℝ) → Option ℝ}
    (hs : is_uniform_electoral_spe n σ) (h : List (Option ℝ)) (hl : h.length < n)
    (hv : ∀ a ∈ h, is_valid_candidate_action a) :
    0 ≤ uniform_electoral_payoff (σ h) (sequential_electoral_play σ (n - h.length) h) := by
  rw [show n - h.length = (n - (h.length + 1)) + 1 by omega]
  exact (hs h hl hv).2 none (by trivial)
