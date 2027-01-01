import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.IsResponsivelyEfficient
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# is_efficient

Topic: social_choice   Node: ef4de5b13cc0

Provenance: formalization of a published result. Source: arXiv:2612.47219 Definition 2

A social choice function f is efficient if for every preference profile R, the chosen set f.apply R is responsively efficient in R.
-/

/-- An SCF is efficient if its output set is responsively efficient at every profile. -/
def is_efficient {N A : Type*} (f : SocialChoiceFunction N A) : Prop := ∀ (R : N → PreferenceRelation A), is_responsively_efficient R (f.apply R)
