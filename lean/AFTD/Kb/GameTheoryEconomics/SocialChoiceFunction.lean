import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# SocialChoiceFunction

Topic: social_choice   Node: da06b4242767

Provenance: formalization of a published result. Source: arXiv:2612.47219 Section 2

A social choice function on voters N and alternatives A maps each profile of preference relations to a nonempty finite set of alternatives.
-/

/-- A social choice function mapping profiles of preference relations to nonempty finite sets of alternatives. -/
structure SocialChoiceFunction (N A : Type*) where
  apply : (N → PreferenceRelation A) → Finset A
  nonempty : ∀ R, (apply R).Nonempty
