import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# kelly_strictly_prefers

Topic: social_choice   Node: f679b217396d

Provenance: formalization of a published result. Source: arXiv:2612.47219 Section 2.1

For a preference relation p on alternatives A and nonempty finite sets of alternatives Y and X (as Finsets), Y is strictly preferred to X under Kelly's extension if every alternative in Y is weakly preferred to every alternative in X under p.rel, and there exist some x in X and y in Y such that y is strictly preferred to x under p (that is, p.rel y x and not p.rel x y).
-/

/-- Kelly's strict preference between nonempty finite sets of alternatives. -/
def kelly_strictly_prefers {A : Type*} (p : PreferenceRelation A) (Y X : Finset A) : Prop := X.Nonempty ∧ Y.Nonempty ∧ (∀ x ∈ X, ∀ y ∈ Y, p.rel y x) ∧ (∃ x ∈ X, ∃ y ∈ Y, p.rel y x ∧ ¬ p.rel x y)
