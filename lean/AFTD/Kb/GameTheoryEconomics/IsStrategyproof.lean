import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SocialChoiceFunction
import AFTD.Kb.GameTheoryEconomics.KellyStrictlyPrefers
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# is_strategyproof

Topic: social_choice   Node: 247290e62d26

Provenance: formalization of a published result. Source: arXiv:2612.47219 Definition 1

A social choice function f is Kelly-strategyproof if for every preference profile R, voter i, and alternative preference relation p', it is not the case that f.apply (Function.update R i p') is strictly preferred to f.apply R under Kelly's extension for voter i's preference R i.
-/

/-- An SCF is Kelly-strategyproof if no voter can strictly Kelly-improve the outcome by misreporting. -/
def is_strategyproof {N A : Type*} [DecidableEq N] (f : SocialChoiceFunction N A) : Prop := ∀ (R : N → PreferenceRelation A) (i : N) (p' : PreferenceRelation A), ¬ kelly_strictly_prefers (R i) (f.apply (Function.update R i p')) (f.apply R)
