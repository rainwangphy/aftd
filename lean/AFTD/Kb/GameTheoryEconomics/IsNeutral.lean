import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.PreferenceRelabel
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# is_neutral

Topic: social_choice   Node: 4bd861cf0cb0

Provenance: formalization of a published result. Source: arXiv:2612.47219 Section 2

A social choice function f is neutral if for every profile R and every permutation σ of alternatives, f applied to the profile relabeled by σ equals the image of f(R) under σ.
-/

/-- An SCF is neutral if relabeling alternatives commutes with the choice function. -/
def is_neutral {N A : Type*} [DecidableEq A] (f : SocialChoiceFunction N A) : Prop := ∀ (R : N → PreferenceRelation A) (σ : Equiv.Perm A), f.apply (fun i => preference_relabel σ (R i)) = (f.apply R).image σ
