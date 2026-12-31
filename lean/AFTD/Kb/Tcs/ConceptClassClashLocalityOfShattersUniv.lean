import AFTD.Prelude
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsSubcubeIn
import AFTD.Kb.Tcs.IsRepresentationMap
import AFTD.Kb.Tcs.ConceptClassShattersSubsetOfShattersUniv

/-!
# concept_class_clash_locality_of_shatters_univ

Topic: learning   Node: 1179a5cfe7a2

Provenance: helper lemma. arXiv:2612.41877, proof of Theorem 4.1

Let C be a concept class of Boolean functions on a finite ground set X that shatters Finset.univ, and let r assign a Boolean function on X to each finite subset of X such that for every set S shattered by C, r S lies in C and the S-cube at r S is contained in C. If for all distinct sets S, R shattered by C whose union S ∪ R is also shattered by C, there exists an element x ∈ S ∪ R such that r S x ≠ r R x, then r is a representation map of C.
-/

open scoped Classical in
/-- When the entire ground set is shattered, local clash-freeness trivially implies a representation map. -/
theorem concept_class_clash_locality_of_shatters_univ
    {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool))
    (h_univ : concept_class_shatters C Finset.univ)
    (r : Finset X → (X → Bool))
    (h_root : ∀ S : Finset X, concept_class_shatters C S → r S ∈ C ∧ is_subcube_in C (r S) S)
    (h_local : ∀ S R : Finset X, concept_class_shatters C S → concept_class_shatters C R →
      concept_class_shatters C (S ∪ R) → S ≠ R → ∃ x ∈ S ∪ R, r S x ≠ r R x) :
    is_representation_map C r := ⟨h_root, fun S R hS hR hne =>
    h_local S R hS hR (concept_class_shatters_subset_of_shatters_univ C h_univ (S ∪ R)) hne⟩
