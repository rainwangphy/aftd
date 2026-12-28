import AFTD.Prelude

/-!
# tensor4_contract_unique_nonzero

Topic: combinatorics   Node: 6f3cbe05b6d7

Provenance: helper lemma. arXiv:2612.39280 Lemma 5.1 (line 621)

Let F be a commutative semiring and n ∈ ℕ. Let T be a 4-tensor over F and e₁, e₂, e₃, e₄ : Fin n → F vectors such that each e_h(i) = 1. If every tuple (i₁, i₂, i₃, i₄) for which e₁(i₁) * e₂(i₂) * e₃(i₃) * e₄(i₄) * T(i₁, i₂, i₃, i₄) ≠ 0 must equal (i, i, i, i), then the 4-fold contraction ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, e₁(i₁) * e₂(i₂) * e₃(i₃) * e₄(i₄) * T(i₁, i₂, i₃, i₄) equals T(i, i, i, i).
-/

open BigOperators in
/-- If (i,i,i,i) is the unique entry on the support of e₁ ⊗ e₂ ⊗ e₃ ⊗ e₄ where T is nonzero, and each e_h(i) = 1, then the 4-fold contraction of T with e₁,...,e₄ equals T(i,i,i,i). -/
theorem tensor4_contract_unique_nonzero
    {n : ℕ} {F : Type*} [CommSemiring F]
    (T : Fin n → Fin n → Fin n → Fin n → F)
    (e₁ e₂ e₃ e₄ : Fin n → F)
    (i : Fin n)
    (he₁ : e₁ i = 1) (he₂ : e₂ i = 1) (he₃ : e₃ i = 1) (he₄ : e₄ i = 1)
    (h_supp : ∀ i₁ i₂ i₃ i₄, e₁ i₁ * e₂ i₂ * e₃ i₃ * e₄ i₄ * T i₁ i₂ i₃ i₄ ≠ 0 →
      i₁ = i ∧ i₂ = i ∧ i₃ = i ∧ i₄ = i) :
    ∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, e₁ i₁ * e₂ i₂ * e₃ i₃ * e₄ i₄ * T i₁ i₂ i₃ i₄ = T i i i i := by
  have h_zero : ∀ i₁ i₂ i₃ i₄, (i₁ ≠ i ∨ i₂ ≠ i ∨ i₃ ≠ i ∨ i₄ ≠ i) →
      e₁ i₁ * e₂ i₂ * e₃ i₃ * e₄ i₄ * T i₁ i₂ i₃ i₄ = 0 := by
    intro i₁ i₂ i₃ i₄ h
    by_contra hne
    have := h_supp i₁ i₂ i₃ i₄ hne
    rcases h with h1 | h2 | h3 | h4
    · exact h1 this.1
    · exact h2 this.2.1
    · exact h3 this.2.2.1
    · exact h4 this.2.2.2
  have h1 : (∑ i₁, ∑ i₂, ∑ i₃, ∑ i₄, e₁ i₁ * e₂ i₂ * e₃ i₃ * e₄ i₄ * T i₁ i₂ i₃ i₄) =
      ∑ i₂, ∑ i₃, ∑ i₄, e₁ i * e₂ i₂ * e₃ i₃ * e₄ i₄ * T i i₂ i₃ i₄ := by
    apply Fintype.sum_eq_single i
    intro i₁ hi₁
    simp [h_zero i₁ _ _ _ (Or.inl hi₁)]
  have h2 : (∑ i₂, ∑ i₃, ∑ i₄, e₁ i * e₂ i₂ * e₃ i₃ * e₄ i₄ * T i i₂ i₃ i₄) =
      ∑ i₃, ∑ i₄, e₁ i * e₂ i * e₃ i₃ * e₄ i₄ * T i i i₃ i₄ := by
    apply Fintype.sum_eq_single i
    intro i₂ hi₂
    simp [h_zero i i₂ _ _ (Or.inr (Or.inl hi₂))]
  have h3 : (∑ i₃, ∑ i₄, e₁ i * e₂ i * e₃ i₃ * e₄ i₄ * T i i i₃ i₄) =
      ∑ i₄, e₁ i * e₂ i * e₃ i * e₄ i₄ * T i i i i₄ := by
    apply Fintype.sum_eq_single i
    intro i₃ hi₃
    simp [h_zero i i i₃ _ (Or.inr (Or.inr (Or.inl hi₃)))]
  have h4 : (∑ i₄, e₁ i * e₂ i * e₃ i * e₄ i₄ * T i i i i₄) =
      e₁ i * e₂ i * e₃ i * e₄ i * T i i i i := by
    apply Fintype.sum_eq_single i
    intro i₄ hi₄
    simp [h_zero i i i i₄ (Or.inr (Or.inr (Or.inr hi₄)))]
  rw [h1, h2, h3, h4]
  simp [he₁, he₂, he₃, he₄]
