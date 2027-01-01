import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# is_anonymous

Topic: social_choice   Node: 867eada28f9c

Provenance: formalization of a published result. Source: arXiv:2612.47219 Section 2

A social choice function f is anonymous if for every profile R and every permutation π of voters, f(R ∘ π) = f(R).
-/

/-- An SCF is anonymous if it is invariant under permutations of voters. -/
def is_anonymous {N A : Type*} (f : SocialChoiceFunction N A) : Prop := ∀ (R : N → PreferenceRelation A) (π : Equiv.Perm N), f.apply (R ∘ π) = f.apply R
