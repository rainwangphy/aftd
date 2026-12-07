import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CcsrScore

/-!
# ccsr_total

Topic: social_choice   Node: 88a4fad4d364

Provenance: helper lemma. step towards condorcet_completed_scoring_half_coalition_sharp_borda_threshold

Total positional score of alternative a under the profile P: the sum over voters of the single-ballot score of a.
-/

/-- Total positional score of an alternative under a profile. -/
def ccsr_total {N A : Type*} [Fintype N] [Fintype A] (t : ℝ)
    (P : N → LinearOrder A) (a : A) : ℝ := ∑ i, ccsr_score t (P i) a
