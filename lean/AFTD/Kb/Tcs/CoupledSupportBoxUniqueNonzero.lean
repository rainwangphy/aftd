import AFTD.Prelude

/-!
# coupled_support_box_unique_nonzero

Topic: combinatorics   Node: 3b007ce510cc

Provenance: helper lemma. arXiv:2612.39280 Lemma 5.1 (lines 615-616)

Let α be an arbitrary type and R be a type with zero. Let T : α → α → α → α → R be a 4-tensor satisfying the coupled support condition: for all i₁, i₂, i₃, i₄ : α, if T i₁ i₂ i₃ i₄ ≠ 0 and ¬ (i₁ = i₂ ∧ i₂ = i₃ ∧ i₃ = i₄), then (i₁ = i₃ ∨ i₂ = i₄) ∧ i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₃ ≠ i₄ ∧ i₄ ≠ i₁. Let i : α and let P₁, P₂, P₃, P₄ : Set α be subsets such that i ∉ P₁, i ∉ P₂, i ∉ P₃, i ∉ P₄, with Disjoint P₁ P₂, Disjoint P₁ P₃, and Disjoint P₂ P₄. Assume that for all j ∈ P₁, k ∈ P₃, T j i k i = 0, and for all j ∈ P₂, k ∈ P₄, T i j i k = 0. Then for all x₁ ∈ insert i P₁, x₂ ∈ insert i P₂, x₃ ∈ insert i P₃, x₄ ∈ insert i P₄, if T x₁ x₂ x₃ x₄ ≠ 0, then x₁ = i ∧ x₂ = i ∧ x₃ = i ∧ x₄ = i.
-/

lemma coupled_support_box_unique_nonzero_helper {α : Type*} {i x : α} {A B : Set α}
    (hA : x ∈ insert i A) (hB : x ∈ insert i B) (hAB : Disjoint A B) :
    x = i := by
  rcases Set.mem_insert_iff.mp hA with rfl | hxA
  · rfl
  · rcases Set.mem_insert_iff.mp hB with rfl | hxB
    · rfl
    · exact False.elim (Set.disjoint_left.mp hAB hxA hxB)

/-- On a box formed by insert i P_h avoiding matched cross-edges, (i,i,i,i) is the unique entry where T is nonzero. -/
theorem coupled_support_box_unique_nonzero {α : Type*} {R : Type*} [Zero R]
    (T : α → α → α → α → R)
    (hT : ∀ i₁ i₂ i₃ i₄ : α, T i₁ i₂ i₃ i₄ ≠ 0 →
      ¬(i₁ = i₂ ∧ i₂ = i₃ ∧ i₃ = i₄) →
      (i₁ = i₃ ∨ i₂ = i₄) ∧ i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₃ ≠ i₄ ∧ i₄ ≠ i₁)
    (i : α) (P₁ P₂ P₃ P₄ : Set α)
    (hi₁ : i ∉ P₁) (hi₂ : i ∉ P₂) (hi₃ : i ∉ P₃) (hi₄ : i ∉ P₄)
    (h12 : Disjoint P₁ P₂) (h13 : Disjoint P₁ P₃) (h24 : Disjoint P₂ P₄)
    (hcross13 : ∀ j ∈ P₁, ∀ k ∈ P₃, T j i k i = 0)
    (hcross24 : ∀ j ∈ P₂, ∀ k ∈ P₄, T i j i k = 0) :
    ∀ x₁ ∈ insert i P₁, ∀ x₂ ∈ insert i P₂, ∀ x₃ ∈ insert i P₃, ∀ x₄ ∈ insert i P₄,
      T x₁ x₂ x₃ x₄ ≠ 0 → x₁ = i ∧ x₂ = i ∧ x₃ = i ∧ x₄ = i := by
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hTnz
  by_cases hc : x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄
  · rcases hc with ⟨h12_eq, h23_eq, h34_eq⟩
    have hx12 : x₁ ∈ insert i P₂ := h12_eq ▸ hx₂
    have h1 : x₁ = i := coupled_support_box_unique_nonzero_helper hx₁ hx12 h12
    have h2 : x₂ = i := h12_eq ▸ h1
    have h3 : x₃ = i := h23_eq ▸ h2
    have h4 : x₄ = i := h34_eq ▸ h3
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨h_eq, h12_ne, h23_ne, h34_ne, h41_ne⟩ := hT x₁ x₂ x₃ x₄ hTnz hc
    rcases h_eq with h13_eq | h24_eq
    · have hx13 : x₁ ∈ insert i P₃ := h13_eq ▸ hx₃
      have h1 : x₁ = i := coupled_support_box_unique_nonzero_helper hx₁ hx13 h13
      have h3 : x₃ = i := h13_eq ▸ h1
      have h2_mem : x₂ ∈ P₂ := by
        rcases Set.mem_insert_iff.mp hx₂ with rfl | h
        · exact False.elim (h12_ne (h1 ▸ rfl))
        · exact h
      have h4_mem : x₄ ∈ P₄ := by
        rcases Set.mem_insert_iff.mp hx₄ with rfl | h
        · exact False.elim (h41_ne (h1 ▸ rfl))
        · exact h
      have h0 : T i x₂ i x₄ = 0 := hcross24 x₂ h2_mem x₄ h4_mem
      rw [h1, h3] at hTnz
      exact False.elim (hTnz h0)
    · have hx24 : x₂ ∈ insert i P₄ := h24_eq ▸ hx₄
      have h2 : x₂ = i := coupled_support_box_unique_nonzero_helper hx₂ hx24 h24
      have h4 : x₄ = i := h24_eq ▸ h2
      have h1_mem : x₁ ∈ P₁ := by
        rcases Set.mem_insert_iff.mp hx₁ with rfl | h
        · exact False.elim (h12_ne (h2 ▸ rfl))
        · exact h
      have h3_mem : x₃ ∈ P₃ := by
        rcases Set.mem_insert_iff.mp hx₃ with rfl | h
        · exact False.elim (h23_ne.symm (h2 ▸ rfl))
        · exact h
      have h0 : T x₁ i x₃ i = 0 := hcross13 x₁ h1_mem x₃ h3_mem
      rw [h2, h4] at hTnz
      exact False.elim (hTnz h0)
