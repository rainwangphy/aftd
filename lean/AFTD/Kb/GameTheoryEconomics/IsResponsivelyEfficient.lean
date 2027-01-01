import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsResponsivelyDominated
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# is_responsively_efficient

Topic: social_choice   Node: a9faed4f9691

Provenance: formalization of a published result. Source: arXiv:2612.47219 Definition 2

A finite set of alternatives S (as a Finset) is responsively efficient in profile R if it is not responsively dominated in R.
-/

/-- A finite set of alternatives S is responsively efficient in profile R if it is not responsively dominated. -/
def is_responsively_efficient {N A : Type*} (R : N → PreferenceRelation A) (S : Finset A) : Prop := ¬ is_responsively_dominated R S
