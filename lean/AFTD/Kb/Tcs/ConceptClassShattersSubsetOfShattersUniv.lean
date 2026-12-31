import AFTD.Prelude
import AFTD.Kb.Tcs.ConceptClassShatters

/-!
# concept_class_shatters_subset_of_shatters_univ

Topic: learning   Node: b438c217b3f5

Provenance: helper lemma. arXiv:2612.41877, proof of Theorem 4.1

If a concept class C of Boolean functions on a finite type X shatters the full ground set Finset.univ, then C shatters every finite subset S of X.
-/

open scoped Classical in
/-- A concept class shattering the whole universe shatters every subset. -/
theorem concept_class_shatters_subset_of_shatters_univ
    {X : Type*} [Fintype X] (C : Finset (X → Bool))
    (h_univ : concept_class_shatters C Finset.univ)
    (S : Finset X) :
    concept_class_shatters C S := by
  intro f
  let g : ↥(Finset.univ : Finset X) → Bool := fun x =>
    if h : (x : X) ∈ S then f ⟨x, h⟩ else false
  obtain ⟨c, hc, hgc⟩ := h_univ g
  refine ⟨c, hc, ?_⟩
  intro s
  have h := hgc ⟨s.1, Finset.mem_univ s.1⟩
  dsimp [g] at h
  rw [if_pos s.2] at h
  exact h
