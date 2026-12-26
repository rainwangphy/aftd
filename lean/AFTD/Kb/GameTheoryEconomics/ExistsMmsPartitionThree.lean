import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# exists_mms_partition_three

Topic: fair_division   Node: ae5298e20843

Provenance: helper lemma. arXiv:2612.40088 Section 2

For any finite set of goods M and nonnegative additive valuation v on M, there exists a 3-partition of M into three disjoint bundles that attains the 3-agent maximin share value for v.
-/

/-- Existence of a 3-partition achieving the 3-agent maximin share. -/
lemma exists_mms_partition_three {α : Type*} [DecidableEq α]
    (M : Finset α) (v : α → NNReal) :
    ∃ P : Fin 3 → Finset α,
      (∀ j, P j ⊆ M) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (P j₁) (P j₂)) ∧
      Finset.univ.biUnion P = M ∧
      (⨆ Q : {Q : Fin 3 → Finset α // (∀ j, Q j ⊆ M) ∧ (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂)) ∧ Finset.univ.biUnion Q = M},
        ⨅ j : Fin 3, ∑ g ∈ Q.val j, v g) ≤
      ⨅ j : Fin 3, ∑ g ∈ P j, v g := by
  let S := {Q : Fin 3 → Finset α //
    (∀ j, Q j ⊆ M) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (Q j₁) (Q j₂)) ∧
    Finset.univ.biUnion Q = M}
  have : Finite S := by
    let f : S → (Fin 3 → {A : Finset α // A ∈ M.powerset}) :=
      fun Q j => ⟨Q.val j, by
        rw [Finset.mem_powerset]
        exact Q.property.1 j⟩
    refine Finite.of_injective f ?_
    intro Q₁ Q₂ h
    apply Subtype.ext
    funext j
    exact congrArg Subtype.val (congrFun h j)
  have hne : Nonempty S := by
    refine ⟨⟨fun j => if j = 0 then M else ∅, ?_, ?_, ?_⟩⟩
    · intro j
      change (if j = 0 then M else ∅) ⊆ M
      by_cases h : j = 0 <;> simp [h]
    · intro j₁ j₂ hne
      fin_cases j₁ <;> fin_cases j₂ <;> simp_all
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj⟩
        change x ∈ (if j = 0 then M else ∅) at hj
        by_cases h : j = 0
        · simpa [h] using hj
        · simp [h] at hj
      · intro hx
        refine ⟨0, ?_⟩
        simpa using hx
  let f : S → NNReal := fun Q => ⨅ j : Fin 3, ∑ g ∈ Q.val j, v g
  obtain ⟨Qmax, hQmax⟩ := Finite.exists_max f
  refine ⟨Qmax.val, Qmax.property.1, Qmax.property.2.1, Qmax.property.2.2, ?_⟩
  apply ciSup_le
  intro Q
  exact hQmax Q
