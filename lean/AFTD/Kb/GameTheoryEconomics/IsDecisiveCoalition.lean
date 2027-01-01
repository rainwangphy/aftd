import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction

/-!
# is_decisive_coalition

Topic: social_choice   Node: 4e8677fd5d32

Provenance: formalization of a published result. Source: arXiv:2612.47219, Section 3, page 9

A coalition of voters J (as a Finset) is decisive for a social choice function f if whenever all voters in J report the same preference relation p, the social outcome f(R) is contained in the top indifference class of p (that is, every alternative in f(R) is weakly preferred to all alternatives in the alternative set under p).
-/

/-- A coalition of voters is decisive for an SCF if unanimous preference by the coalition forces the outcome into the top class. -/
def is_decisive_coalition {N A : Type*} (f : SocialChoiceFunction N A) (J : Finset N) : Prop := ∀ (R : N → PreferenceRelation A) (p : PreferenceRelation A),
    (∀ j ∈ J, R j = p) → ∀ x ∈ f.apply R, ∀ y : A, p.rel x y
