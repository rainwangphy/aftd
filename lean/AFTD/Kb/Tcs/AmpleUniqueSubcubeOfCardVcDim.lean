import AFTD.Prelude
import AFTD.Kb.Tcs.ConceptClassShatters
import AFTD.Kb.Tcs.IsAmpleClass
import AFTD.Kb.Tcs.IsSubcubeIn

/-!
# ample_unique_subcube_of_card_vcDim

Topic: learning   Node: 3eedf49f8a57

Provenance: helper lemma. arXiv:2612.41877, proof of Corollary 4.2

Let C be an ample concept class on a finite ground set X with VC dimension at most d, and let T be a set shattered by C of cardinality d. If c₁ and c₂ are concepts in C whose T-cubes are contained in C, then c₁ and c₂ agree on all elements outside T.
-/

/-- In an ample class of VC dimension at most d, any shattered set of size d has a unique subcube. -/
lemma ample_unique_subcube_of_card_vcDim
    {X : Type*} [Fintype X] [DecidableEq X]
    (C : Finset (X → Bool)) (h_amp : is_ample_class C)
    (d : ℕ) (h_vc : ∀ S : Finset X, concept_class_shatters C S → S.card ≤ d)
    (T : Finset X) (hT : concept_class_shatters C T) (hT_card : T.card = d)
    (c₁ c₂ : X → Bool)
    (hc₁ : c₁ ∈ C ∧ is_subcube_in C c₁ T)
    (hc₂ : c₂ ∈ C ∧ is_subcube_in C c₂ T) :
    ∀ x ∉ T, c₁ x = c₂ x := by
  intro x hx
  by_contra h_ne
  have hT' : concept_class_shatters C (insert x T) := by
    intro f
    have hcases : f ⟨x, Finset.mem_insert_self x T⟩ = c₁ x ∨
                  f ⟨x, Finset.mem_insert_self x T⟩ = c₂ x := by
      revert h_ne
      cases c₁ x <;> cases c₂ x <;> cases f ⟨x, Finset.mem_insert_self x T⟩ <;> decide
    cases hcases with
    | inl hf =>
      let c' : X → Bool := fun y =>
        if hy : y ∈ T then f ⟨y, Finset.mem_insert_of_mem hy⟩ else c₁ y
      have hc'C : c' ∈ C := by
        apply hc₁.2
        intro y hy
        dsimp [c']
        rw [dif_neg hy]
      refine ⟨c', hc'C, ?_⟩
      rintro ⟨y, hy⟩
      dsimp [c']
      split_ifs with hyT
      · congr 1
      · have hyx : y = x := by
          cases Finset.mem_insert.mp hy with
          | inl h => exact h
          | inr h => exact False.elim (hyT h)
        subst hyx
        exact hf.symm
    | inr hf =>
      let c' : X → Bool := fun y =>
        if hy : y ∈ T then f ⟨y, Finset.mem_insert_of_mem hy⟩ else c₂ y
      have hc'C : c' ∈ C := by
        apply hc₂.2
        intro y hy
        dsimp [c']
        rw [dif_neg hy]
      refine ⟨c', hc'C, ?_⟩
      rintro ⟨y, hy⟩
      dsimp [c']
      split_ifs with hyT
      · congr 1
      · have hyx : y = x := by
          cases Finset.mem_insert.mp hy with
          | inl h => exact h
          | inr h => exact False.elim (hyT h)
        subst hyx
        exact hf.symm
  have hcard := h_vc (insert x T) hT'
  rw [Finset.card_insert_of_notMem hx, hT_card] at hcard
  omega
