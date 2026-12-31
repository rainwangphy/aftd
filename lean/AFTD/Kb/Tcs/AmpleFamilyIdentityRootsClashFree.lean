import AFTD.Prelude

/-!
# ample_family_identity_roots_clash_free

Topic: learning   Node: aaec00163368

Provenance: helper lemma. folklore

For any two distinct finite sets S and T, there exists an element x in their union S ∪ T that belongs to one of the sets but not the other, so the identity choice of roots r(S) = S and r(T) = T never clashes.
-/

/-- The identity assignment of roots to sets is clash-free: any two distinct sets differ on their union. -/
theorem ample_family_identity_roots_clash_free {α : Type*} [DecidableEq α]
    (S T : Finset α) (hne : S ≠ T) :
    ∃ x ∈ S ∪ T, (x ∈ S) ≠ (x ∈ T) := by
  obtain ⟨x, hx⟩ : ∃ x, ¬(x ∈ S ↔ x ∈ T) := by
    contrapose! hne
    ext x
    exact hne x
  refine ⟨x, ?_, ?_⟩
  · by_cases hS : x ∈ S
    · exact Finset.mem_union_left T hS
    · have hT : x ∈ T := by tauto
      exact Finset.mem_union_right S hT
  · intro heq
    apply hx
    rw [heq]
