import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsValidCandidateAction
import AFTD.Kb.GameTheoryEconomics.UniformElectoralPayoff
import AFTD.Kb.GameTheoryEconomics.SequentialElectoralPlay

/-!
# is_uniform_electoral_spe

Topic: equilibria   Node: 1ad12f4ff558

Provenance: formalization of a published result. Source: arXiv:2612.23214, Section 2, specialized to the uniform electorate on [0,1]. Pure strategies are functions of the full history. Each player moves once.

For natural n and a pure strategy profile σ from lists of optional reals to optional reals, define subgame perfection in the n-player uniform election as follows. For every history h of type List (Option ℝ) with h.length < n and is_valid_candidate_action b for every b in h, require both is_valid_candidate_action (σ h) and the following inequality for every a of type Option ℝ satisfying is_valid_candidate_action a. The uniform_electoral_payoff of a in sequential_electoral_play σ (n - (h.length + 1)) (h ++ [a]) is at most the uniform_electoral_payoff of σ h in sequential_electoral_play σ (n - (h.length + 1)) (h ++ [σ h]). This covers off-path histories. Each player moves only once.
-/

def is_uniform_electoral_spe (n : ℕ) (σ : List (Option ℝ) → Option ℝ) : Prop :=
  ∀ h : List (Option ℝ), h.length < n → (∀ b ∈ h, is_valid_candidate_action b) →
    is_valid_candidate_action (σ h) ∧
    ∀ a : Option ℝ, is_valid_candidate_action a →
      uniform_electoral_payoff a (sequential_electoral_play σ (n - (h.length + 1)) (h ++ [a])) ≤
        uniform_electoral_payoff (σ h)
          (sequential_electoral_play σ (n - (h.length + 1)) (h ++ [σ h]))
