import AFTD.Prelude

/-!
# is_family_representation_map

Topic: learning   Node: 3567e231d3bd

Provenance: helper lemma. step towards ample_class_representation_four_and_up

For a finite family F of finite subsets of a type α with decidable equality and a map r : Finset α → Finset α, r is a family representation map of F if: for every shattered set S ∈ F.shatterer, r S ∈ F and every u : Finset α agreeing with r S at all points outside S belongs to F (i.e. the S-cube at r S is contained in F); and for any two distinct shattered sets S ≠ T the sets r S and r T differ at some point of S ∪ T.
-/

/-- A clash-free root system (representation map) for a finite set family F, in Mathlib's shatterer language; corresponds to a representation map in the ample-class sense. -/
def is_family_representation_map {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (r : Finset α → Finset α) : Prop := (∀ S ∈ F.shatterer, r S ∈ F ∧
      ∀ u : Finset α, (∀ x, x ∉ S → (x ∈ u ↔ x ∈ r S)) → u ∈ F) ∧
    ∀ S ∈ F.shatterer, ∀ T ∈ F.shatterer, S ≠ T → ∃ x ∈ S ∪ T, (x ∈ r S) ≠ (x ∈ r T)
