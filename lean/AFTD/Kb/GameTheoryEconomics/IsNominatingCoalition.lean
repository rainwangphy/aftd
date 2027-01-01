import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction

/-!
# is_nominating_coalition

Topic: social_choice   Node: 35c5b7263662

Provenance: formalization of a published result. Source: arXiv:2612.47219, Section 3, page 9

A coalition of voters J (as a Finset) is nominating for a social choice function f if whenever all voters in J report the same preference relation p, the social outcome f(R) intersects the top indifference class of p (that is, there exists some alternative in f(R) that is weakly preferred to all alternatives in the alternative set under p).
-/

/-- A coalition of voters is nominating for an SCF if unanimous preference by the coalition forces the outcome to intersect the top class. -/
def is_nominating_coalition {N A : Type*} (f : SocialChoiceFunction N A) (J : Finset N) : Prop := ∀ (R : N → PreferenceRelation A) (p : PreferenceRelation A),
    (∀ j ∈ J, R j = p) → ∃ x ∈ f.apply R, ∀ y : A, p.rel x y
