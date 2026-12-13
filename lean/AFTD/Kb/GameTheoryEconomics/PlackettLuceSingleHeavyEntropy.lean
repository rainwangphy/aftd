import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PlackettLuceSingleHeavyProfile
import AFTD.Kb.GameTheoryEconomics.PlackettLuceEntropy

/-!
# plackett_luce_single_heavy_entropy

Topic: social_choice   Node: 828287cb13c0

Provenance: helper lemma. step towards plackett_luce_ranking_entropy_sharp_given_winner_entropy

psi_n(a): the Plackett-Luce ranking entropy of the single-heavy reference vector (a, (1-a)/(n-1), ..., (1-a)/(n-1)) on {0, ..., n-1}.
-/

/-- psi_n(a): the Plackett-Luce ranking entropy of the single-heavy reference on n alternatives. -/
noncomputable def plackett_luce_single_heavy_entropy (n : ℕ) (a : ℝ) : ℝ := plackett_luce_entropy (plackett_luce_single_heavy_profile n a) (Finset.range n)
