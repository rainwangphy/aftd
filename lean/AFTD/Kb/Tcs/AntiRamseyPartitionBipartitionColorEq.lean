import AFTD.Prelude

/-!
# anti_ramsey_partition_bipartition_color_eq

Topic: combinatorics   Node: 4048055d0047

Provenance: helper lemma. arXiv:2612.30376 Lemma 4.4

Let r ≥ 3 and let f be a colouring of the non-empty proper subsets of Fin r. If f admits no rainbow partition of size 2, then for every non-empty proper subset A of Fin r, f(A) = f((Finset.univ : Finset (Fin r)) \ A).
-/

/-- If a colouring of the non-empty proper subsets of Fin r admits no rainbow 2-partition, complementary sets have the same colour. -/
theorem anti_ramsey_partition_bipartition_color_eq
    (r : ℕ) (hr : 3 ≤ r) {C : Type*}
    (f : {S : Finset (Fin r) // S.Nonempty ∧ S ≠ Finset.univ} → C)
    (h_no2 : ¬ ∃ P : Finpartition (⊤ : Finset (Fin r)),
      P.parts.card = 2 ∧
      ∀ ⦃s₁ : Finset (Fin r)⦄, s₁ ∈ P.parts → ∀ ⦃s₂ : Finset (Fin r)⦄, s₂ ∈ P.parts →
        ∀ (hp₁ : s₁.Nonempty ∧ s₁ ≠ Finset.univ) (hp₂ : s₂.Nonempty ∧ s₂ ≠ Finset.univ),
          f ⟨s₁, hp₁⟩ = f ⟨s₂, hp₂⟩ → s₁ = s₂)
    (A : Finset (Fin r)) (hA1 : A.Nonempty) (hA2 : A ≠ Finset.univ)
    (hAc1 : (Finset.univ \ A).Nonempty) (hAc2 : Finset.univ \ A ≠ Finset.univ) :
    f ⟨A, ⟨hA1, hA2⟩⟩ = f ⟨Finset.univ \ A, ⟨hAc1, hAc2⟩⟩ := by
  have _ := hr
  by_contra h_ne
  have hA_bot : A ≠ ⊥ := hA1.ne_empty
  have hAc_bot : Finset.univ \ A ≠ ⊥ := hAc1.ne_empty
  have h_disj : Disjoint A (Finset.univ \ A) := disjoint_sdiff_self_right
  have h_sup : A ⊔ (Finset.univ \ A) = ⊤ := by ext x; simp
  let P₀ := Finpartition.indiscrete hA_bot
  let P := P₀.extend hAc_bot h_disj h_sup
  apply h_no2
  refine ⟨P, ?_, ?_⟩
  · rw [Finpartition.card_extend]
    simp [P₀]
  · intro s₁ hs₁ s₂ hs₂ hp₁ hp₂ hfeq
    have h_parts : P.parts = {Finset.univ \ A, A} := rfl
    rw [h_parts] at hs₁ hs₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs₁ hs₂
    rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
    · rfl
    · exfalso
      exact h_ne hfeq.symm
    · exfalso
      exact h_ne hfeq
    · rfl
