import AFTD.Prelude

/-!
# concept_class_shatters

Topic: learning   Node: 4ac81e4eff48

Provenance: formalization of a published result. Source: arXiv:2612.41877 Section 2 line 136

For a finite set C of Boolean functions X → Bool on a type X and a finite subset S : Finset X, C shatters S if every function f : S → Bool is the restriction to S of some concept c ∈ C (i.e. c x = f x for all x in S).
-/

/-- A concept class C shatters a subset S if every Boolean pattern on S is realized by some concept in C. -/
def concept_class_shatters {X : Type*} (C : Finset (X → Bool)) (S : Finset X) : Prop := ∀ f : S → Bool, ∃ c ∈ C, ∀ x : S, c (x : X) = f x
