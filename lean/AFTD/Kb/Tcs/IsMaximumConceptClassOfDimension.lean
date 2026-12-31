import AFTD.Prelude
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# is_maximum_concept_class_of_dimension

Topic: learning   Node: 81aa1bd8633b

Provenance: formalization of a published result. Source: Chalopin, Chepoi, Moran and Warmuth, arXiv:1812.02099, Sections 2 and 5, maximum classes via equality in the shattering and Sauer bounds.

For a finite type X with decidable equality, a finite class C of Boolean functions on X is maximum of dimension d if d is at most the cardinality of X, C is nonempty with as many concepts as shattered subsets, and for every finite subset S of X, C realizes every Boolean pattern on S if and only if S has cardinality at most d.
-/

/-- A maximum Boolean class of VC dimension d, expressed by its shattered sets. -/
def is_maximum_concept_class_of_dimension {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (d : ℕ) : Prop := d ≤ Fintype.card X ∧ is_ample_class C ∧
    ∀ S : Finset X, concept_class_shatters C S ↔ S.card ≤ d
