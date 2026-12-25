import AFTD.Prelude

/-!
# involution_principle_unique_step

Topic: combinatorics   Node: fd3c8361092f

Provenance: helper lemma. arXiv:2612.39290 Lemma 2.1 (Explicit bijections of Ramanujan congruences based on rank and crank)

Let X be a set, U : X -> X, dom(V) a subset of X, and V : X -> X. If an element x has two termination indices k_1 and k_2 for the iterated sequence (U ∘ V)^j (U x) leaving dom(V) for the first time, then k_1 = k_2 and the resulting endpoints are identical.
-/

/-- Uniqueness of the stopping step and endpoint for the alternating walk. -/
theorem involution_principle_unique_step
    {α : Type*}
    (U : α → α) (domV : Set α) (V : α → α) (x : α) (k₁ k₂ : ℕ)
    (h₁ : ∀ j < k₁, (U ∘ V)^[j] (U x) ∈ domV) (hend₁ : (U ∘ V)^[k₁] (U x) ∉ domV)
    (h₂ : ∀ j < k₂, (U ∘ V)^[j] (U x) ∈ domV) (hend₂ : (U ∘ V)^[k₂] (U x) ∉ domV) :
    k₁ = k₂ ∧ (U ∘ V)^[k₁] (U x) = (U ∘ V)^[k₂] (U x) := by
  have hk : k₁ = k₂ := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact hend₁ (h₂ k₁ hlt)
    · exact hend₂ (h₁ k₂ hgt)
  subst hk
  exact ⟨rfl, rfl⟩
