import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PreferenceRelation

/-!
# is_responsively_dominated

Topic: social_choice   Node: cbc6bbb1eea3

Provenance: formalization of a published result. Source: arXiv:2612.47219 Definition 2

A finite set of alternatives S (as a Finset) is responsively dominated in preference profile R if there exist finite sets of alternatives X and Y (as Finsets) such that X is nonempty, X is a subset of S, X and Y have equal cardinality, and there exists a family of bijections φ from X to Y for each voter i in N such that every voter i weakly prefers φ(i)(x) to x under (R i).rel for all x in X, and some voter i strictly prefers φ(i)(x) to x (that is, (R i).rel (φ(i)(x)) x and not (R i).rel x (φ(i)(x))) for some x in X.
-/

/-- A finite set of alternatives S is responsively dominated in preference profile R. -/
def is_responsively_dominated {N A : Type*} (R : N → PreferenceRelation A) (S : Finset A) : Prop := ∃ (X Y : Finset A), X.Nonempty ∧ X ⊆ S ∧ X.card = Y.card ∧
    ∃ (φ : N → X ≃ Y),
      (∀ (i : N) (x : X), (R i).rel (φ i x : A) (x : A)) ∧
      (∃ (i : N) (x : X), (R i).rel (φ i x : A) (x : A) ∧ ¬ (R i).rel (x : A) (φ i x : A))
