import AFTD.Prelude
import AFTD.Kb.Tcs.IsSubcubeIn
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# is_representation_map

Topic: learning   Node: 35e91b354dfe

Provenance: formalization of a published result. Source: arXiv:2612.41877 Definition 2.1

For a concept class C on a finite ground set X, a map r assigning a concept to each finite subset of X is a representation map if for every set S shattered by C, r(S) lies in C with its S-cube contained in C, and for every pair of distinct sets S, R shattered by C, r(S) and r(R) differ on some element of S ∪ R.
-/

/-- A map assigning roots to shattered sets is a representation map if each root has its cube in C and no two shattered sets clash. -/
def is_representation_map {X : Type*} [DecidableEq X] (C : Finset (X → Bool))
    (r : Finset X → (X → Bool)) : Prop := (∀ S : Finset X, concept_class_shatters C S → r S ∈ C ∧ is_subcube_in C (r S) S) ∧
  (∀ S R : Finset X, concept_class_shatters C S → concept_class_shatters C R → S ≠ R →
    ∃ x ∈ S ∪ R, r S x ≠ r R x)
